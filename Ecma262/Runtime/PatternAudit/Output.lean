module

public import Ecma262.Runtime.PatternAudit.Aligned

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PatternAudit.Output
open ArrayInstances Invariants RegExp DestructuringAudit.Fresh
open TemplateAudit (Arrays Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {c : Cell} {o : ObjectId} {h final : Heap} {k : Key}

private theorem two (r : Realm) : Ready (initial r 2) 2 := by
  obtain ⟨valid,_,ext,_,len,absent⟩ := initial_properties r none (n := 2) (by decide)
  refine ⟨valid,shape_at valid ⟨by decide,len⟩,ext,?_⟩
  intro k p ne found
  rw [absent k ne] at found
  contradiction

def put (c : Cell) (k : Key) (v : Value) := {c with base := c.base.put k (data v)}

def Write (δ : Dispatch) (h : Heap) (o : ObjectId) (k : Key) (v : Value) (final : Heap) :=
  Executes δ h (.invoke o (.defineOwn k (dataDescriptor v))) final (.ok true)

private theorem writes {v : Value}
    (run : Runs δ h (createDataPropertyOrThrow o k v) final (.ok ())) :
    Write δ h o k v final := by
  cases run with
  | step op after =>
    rename_i mid answer
    cases answer with
    | error => cases after
    | ok b => cases b <;> cases after; exact op

private theorem add (arrays : Arrays δ) (ok : Ready c 2) (found : h.objects o = some c)
    (ne : k ≠ lengthKey) (lt : ∀ i, Ordinary.arrayIndex k = some i → i < 2) (v : Value) :
    Ready (put c k v) 2 ∧ Write δ h o k v (h.set o (put c k v)) := by
  have shape := TemplateAudit.shape_put ok.shape ne lt (data v)
  refine ⟨⟨replace ok.valid shape,shape,ok.extensible,?_⟩,writes ?_⟩
  · intro l p diff own
    by_cases e : l = k
    · subst l
      exact ⟨v,by simpa [put,Ordinary.put,eq_comm] using own⟩
    · exact ok.defaultData l p diff (by simpa [put,Ordinary.put,e] using own)
  · cases e : Ordinary.arrayIndex k with
    | none => exact (TemplateAudit.nonindex arrays found ok.valid ne e (ok.allows ne v)).run
    | some i => exact (TemplateAudit.below arrays found ok.valid ok.shape e (lt _ e)
        (ok.allows ne v)).run

private theorem keyOne (δ : Dispatch) (h : Heap) :
    Number.ToString (Number.ofInt 1) decimal (lit "1") := by
  obtain ⟨k,idx,render⟩ := TemplateAudit.key_at δ h (i := 1) (by decide)
  have e : k = key "1" := index_unique idx (by decide +kernel)
  cases e
  obtain ⟨_,s,format,e⟩ := (index_run _ _ _ _).mp render.run
  cases e
  exact format

def output (r : Realm) (s : JSString) (i : Nat) (full captured : JSString) :=
  let a := put (initial r 2) (key "index") (.number (Number.ofInt i))
  let b := put a (key "input") (.string s)
  let c := put b (key "0") (.string full)
  let d := put c (key "groups") .undefined
  put d (key "1") (.string captured)

theorem shape (r : Realm) (s : JSString) (i : Nat) (full captured : JSString) :
    let c := (output r s i full captured).base
    c.prototype = some r.arrayProto ∧ c.own lengthKey = some (lengthProp 2 true) ∧
      c.own (key "index") = some (data (.number (Number.ofInt i))) ∧
      c.own (key "input") = some (data (.string s)) ∧
      c.own (key "0") = some (data (.string full)) ∧
      c.own (key "1") = some (data (.string captured)) ∧
      c.own (key "groups") = some (data .undefined) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


open RegExpResults

/-- A concrete execution of the result construction for one participating,
unnamed capture without the d flag. No assumption of successful property
writes. The ordinary and indexed definitions run via array dispatch. -/
theorem array (arrays : Arrays δ) (r : Realm) (s : JSString) (i stop : Nat) (group : MatchRecord)
    (tree : Grammar.Node) (n : countLeftCapturingParensWithin tree = 1)
    (names : resultCaptureNames tree = some [none]) (plain : tree.contains .GroupName = false)
    (whole : matchBounds s ⟨i,stop⟩ = true) (range : matchBounds s group = true)
    (fresh : h.objects o = none) :
    ∃ last, Runs δ h (regExpResultArray r s i ⟨stop,[some group]⟩ tree false) last (.ok o) ∧
      last.objects o = some (output r s i (StringFn.interval s i stop)
        (StringFn.interval s group.start group.stop)) := by
  let first := initial r 2
  let a := put first (key "index") (.number (Number.ofInt i))
  let b := put a (key "input") (.string s)
  let c := put b (key "0") (.string (StringFn.interval s i stop))
  let d := put c (key "groups") .undefined
  let firstHeap := h.set o first
  let ha := firstHeap.set o a
  let hb := ha.set o b
  let hc := hb.set o c
  let hd := hc.set o d
  let result := output r s i (StringFn.interval s i stop) (StringFn.interval s group.start group.stop)
  obtain ⟨ra,pa⟩ := add arrays (two r) (h.get_set o first) (k := key "index")
    (by decide) (by simp [show Ordinary.arrayIndex (key "index") = none by decide +kernel])
    (.number (Number.ofInt i))
  obtain ⟨rb,pb⟩ := add arrays ra (firstHeap.get_set o a) (k := key "input")
    (by decide) (by simp [show Ordinary.arrayIndex (key "input") = none by decide +kernel])
    (.string s)
  obtain ⟨rc,pc⟩ := add arrays rb (ha.get_set o b) (k := key "0")
    (by decide) (by rw [show Ordinary.arrayIndex (key "0") = some 0 by decide +kernel]; simp)
    (.string (StringFn.interval s i stop))
  obtain ⟨rd,pd⟩ := add arrays rc (hb.get_set o c) (k := key "groups")
    (by decide) (by simp [show Ordinary.arrayIndex (key "groups") = none by decide +kernel])
    .undefined
  obtain ⟨_,pe⟩ := add arrays rd (hc.get_set o d) (k := key "1")
    (by decide) (by rw [show Ordinary.arrayIndex (key "1") = some 1 by decide +kernel]; simp)
    (.string (StringFn.interval s group.start group.stop))
  refine ⟨hd.set o result,?_,hd.get_set o result⟩
  simp only [regExpResultArray,n,plain,names,getMatchString,whole,
    List.length_cons,List.length_nil,↓reduceIte]
  refine .step (.alloc fresh) (.step pa (.step pb (.step pc (.step pd ?_))))
  change Runs δ hd (do
    let _ ← putCaptures s o none [some group] [none]
    return o) _ _
  simp only [putCaptures,List.zip_cons_cons,List.zipIdx_cons,List.forIn_cons,getMatchString,range,↓reduceIte]
  exact .step (.format (keyOne δ h)) (.step pe .done)

end Ecma262.Runtime.PatternAudit.Output
