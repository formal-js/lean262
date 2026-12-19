module

public import Ecma262.Runtime.JSONAudit.Reviver
public import Ecma262.Runtime.StandardConstructors.ArrayExecution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONAudit
open JSON
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h mid final : Heap} {o fn root context result err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {s : JSString}
  {source : JSString} {value : Value}

open StandardConstructors (inside restore)
open StandardConstructors.Array
open DestructuringAudit.Fresh (newLength)
open ArrayInstances

abbrev ArrayReady (r : Realm) (h : Heap) := StandardConstructors.Installed r h .array

private theorem keepArray (live : ArrayReady r h)
    (same : ∀ i, h.objects i ≠ none → final.objects i = h.objects i) : ArrayReady r final := by
  obtain ⟨obj,atFn,info⟩ := live.function
  refine ⟨⟨obj,(same _ (by simp [atFn])).trans atFn,info⟩,?_⟩
  have back := live.back
  unfold StandardObjects.own at back ⊢
  rw [same _ (by intro missing; rw [missing] at back; contradiction)]
  exact back

/-- Filling a returned array preserves every other object, in particular
the exact source property on the context passed in as element two. -/
private theorem fillPreserves {δ : Dispatch} {vs : List Value}
    (arrays : TemplateAudit.Arrays δ) (live : h.objects o = some c)
    (state : Contents proto n vs c) (rest : List Value) (bound : vs.length + rest.length ≤ n) :
    ∃ last cell, Runs δ h (fill o vs.length rest) last (.ok o) ∧ last.objects o = some cell ∧
      Contents proto n (vs ++ rest) cell ∧ ∀ i, i ≠ o → last.objects i = h.objects i := by
  induction rest generalizing h vs c with
  | nil => exact ⟨_,_,.done,live,by simpa using state,fun _ _ => rfl⟩
  | cons v rest ih =>
    have small := state.ready.shape.bound
    rw [List.length_cons] at bound
    have lt : vs.length < 2^32 - 1 := by omega
    obtain ⟨key,idx,render⟩ := TemplateAudit.key_at δ h lt
    obtain ⟨_,s,format,eq⟩ := (DestructuringAudit.Fresh.index_run _ _ _ _).mp render.run
    cases eq
    have define := state.ready.definition arrays live format v
    have next := state.add v idx format
    rw [newLength,ite_eq_left lt,Nat.max_eq_left (by omega)] at next
    obtain ⟨last,cell,done,found,correct,restored⟩ := ih (Heap.get_set h o _) next (by simp;omega)
    rw [List.length_append,List.length_singleton] at done
    rw [List.append_assoc,List.singleton_append] at correct
    rw [fill_cons]
    exact ⟨_,_,.bind_normal render.run (.bind_normal define.run done),found,correct,
      fun _ ne => (restored _ ne).trans (Heap.get_other _ _ _ _ ne)⟩

private theorem capture (live : ArrayReady r h) (fresh : h.objects result = none)
    (root : ObjectId) (value : Value) (context : ObjectId) :
    ∃ last cell, Runs (ecmaDispatch r) h
      (call (.object r.arrayConstructor) (.object root) (parameters value context))
      last (.ok (.object result)) ∧
      last.objects result = some cell ∧ Contents r.arrayProto 3 (parameters value context) cell ∧
      ∀ i, i ≠ result → last.objects i = h.objects i := by
  let current := inside h r .array
  let array := ArrayInstances.initial r 3 (some r.arrayProto)
  have state := StandardConstructors.Array.fresh r r.arrayProto (n := 3) (by decide)
  obtain ⟨last,cell,run,seen,props,rest⟩ := fillPreserves (TemplateAudit.ecma r {} {} none)
    (Heap.get_set current result array) state (parameters value context) (by simp [parameters])
  refine ⟨restore h last,cell,?_,seen,props,fun i ne => (rest _ ne).trans (Heap.get_other _ _ _ _ ne)⟩
  apply (live.array_equivalence _ _).mpr
  have created : Runs (ecmaDispatch r) current
      (StandardConstructors.create r r.arrayConstructor (parameters value context) .array) last (.ok result) := by
    apply Runs.bind_normal (live.pushed.lookup Realm.arrayProto)
    have alloc : Runs (ecmaDispatch r) current (arrayCreate r 3 (some r.arrayProto))
        (current.set result array) (.ok result) := .step (.alloc fresh) .done
    exact Runs.bind_normal alloc run
  exact .bind_normal (live.new _ created) .done

/-- A built-in Array reviver returns all three callback arguments, so
both the value and its original spelling can be read by ordinary code.
The source can differ from the decoded value and excludes surrounding
JSON whitespace. The two wrapper objects and the array are distinct. -/
theorem Installed.captured (installed : Installed r h) (arrays : ArrayReady r h)
    (doc : Parser.document r.options.roundUp s = some (.atom source value))
    (free : h.objects root = none) (space : h.objects context = none) (room : h.objects result = none)
    (diff : context ≠ root) (sep : result ≠ root) (ne : result ≠ context) :
    Records.Source r.options.roundUp s.val source value ∧
    ∃ last cell, Public (ecmaDispatch r) r h .parse [.string s,.object r.arrayConstructor]
      last (.ok (.object result)) ∧
      last.objects result = some cell ∧ Contents r.arrayProto 3 (parameters value context) cell ∧
      last.objects root = some (field r (.str JSString.empty) value) ∧
      Runs (ecmaDispatch r) last (get context (key "source")) last (.ok (.string source)) := by
  have src := Records.source_of_origin doc .here
  have simple : value.kind ≠ .object := by
    rcases src.literal with literal|⟨str,rfl,_⟩
    · cases literal <;> intro impossible <;> contradiction
    · intro impossible; contradiction
  obtain ⟨parseId,lookup,link⟩ := installed.lookup (initial := r) (opts := {})
    (host := {}) (policy := none) .parse
  let active := enter h r parseId
  let start := beforeCall active r root context value source
  have live : ArrayReady r start := keepArray arrays (by
    intro i present
    have a : i ≠ root := by rintro rfl; contradiction
    have b : i ≠ context := by rintro rfl; contradiction
    simp only [start,beforeCall,afterWrap,Heap.get_other _ _ _ _ b,Heap.get_other _ _ _ _ a]
    rfl)
  have fresh : start.objects result = none := by
    simp only [start,beforeCall,afterWrap,Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ sep]
    exact room
  obtain ⟨last,cell,called,found,contents,kept⟩ := capture live fresh root value context
  obtain ⟨fn,seen,_,_,yes,_⟩ := arrays.function
  have run := parsePrimitive doc simple (h := active) free space diff seen yes called
  refine ⟨src,{last with contexts := h.contexts},cell,⟨parseId,lookup,link.observed_iff.mpr
    ⟨last,run,rfl⟩⟩,found,contents,?_,?_⟩
  · change last.objects root = _
    rw [kept root sep.symm]
    simp only [start,beforeCall,Heap.get_other _ _ _ _ diff.symm,afterWrap,Heap.get_set]
  · apply getField (r := r)
    exact (kept context ne.symm).trans (Heap.get_set ..)

end Ecma262.Runtime.JSONAudit
