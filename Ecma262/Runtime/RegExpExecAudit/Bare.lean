module

public import Ecma262.Runtime.RegExpExecAudit.Reentry
public import Ecma262.Runtime.RegExpExecAudit.LastIndex
public import Ecma262.Runtime.PatternAudit.Output

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

namespace Bare
open TemplateAudit (Exact Arrays shape_put below nonindex)
open PatternAudit.Output (put)
open ArrayInstances (shape_at initial_properties replace Shape)
open DestructuringAudit.Fresh (data)
open RegExp (countLeftCapturingParensWithin)
open RegExpResults (resultCaptureNames)
variable {j t : Nat} {tree : Grammar.Node}

def result (r : Realm) (s : JSString) (j t : Nat) :=
  let base := ArrayInstances.initial r 1
  let a := put base (key "index") (.number (.ofInt j))
  let b := put a (key "input") (.string s)
  let d := put b (key "0") (.string (StringFn.interval s j t))
  put d (key "groups") .undefined

def filled (r : Realm) (s : JSString) (j t : Nat) (h : Heap) (o : ObjectId) :=
  let base := ArrayInstances.initial r 1
  let a := put base (key "index") (.number (.ofInt j))
  let b := put a (key "input") (.string s)
  let d := put b (key "0") (.string (StringFn.interval s j t))
  ((((h.set o base).set o a).set o b).set o d).set o (result r s j t)

theorem shape (r : Realm) (s : JSString) (j t : Nat) :
    let b := (result r s j t).base
    b.prototype = some r.arrayProto ∧ b.own lengthKey = some (ArrayInstances.lengthProp 1 true) ∧
      b.own (key "index") = some (data (.number (.ofInt j))) ∧
      b.own (key "input") = some (data (.string s)) ∧
      b.own (key "0") = some (data (.string (StringFn.interval s j t))) ∧
      b.own (key "groups") = some (data .undefined) ∧ b.own (key "indices") = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure NoCaptures (tree : Grammar.Node) : Prop where
  count : countLeftCapturingParensWithin tree = 0
  names : resultCaptureNames tree = some []
  plain : tree.contains .GroupName = false

private def fill (s : JSString) (j t : Nat) (arr : ObjectId) : Program ObjectId := do
  createDataPropertyOrThrow arr (key "index") (.number (.ofInt j))
  createDataPropertyOrThrow arr (key "input") (.string s)
  createDataPropertyOrThrow arr (key "0") (.string (StringFn.interval s j t))
  createDataPropertyOrThrow arr (key "groups") .undefined
  return arr

private theorem fill_exact (arrays : Arrays δ) :
    Exact δ (h.set id (ArrayInstances.initial r 1)) (fill s j t id) (filled r s j t h id) id := by
  let base := ArrayInstances.initial r 1
  let a := put base (key "index") (.number (.ofInt j))
  let b := put a (key "input") (.string s)
  let d := put b (key "0") (.string (StringFn.interval s j t))
  have idx : Ordinary.arrayIndex (key "index") = none := by decide +kernel
  have inp : Ordinary.arrayIndex (key "input") = none := by decide +kernel
  have zero : Ordinary.arrayIndex (key "0") = some 0 := by decide +kernel
  obtain ⟨valid,_,_,_,len,_⟩ := initial_properties r none (n := 1) (by decide)
  have start : Shape base.base 1 true := shape_at valid ⟨by decide,len⟩
  have na : Shape a.base 1 true := shape_put start (by decide) (by simp [idx]) _
  have nb : Shape b.base 1 true := shape_put na (by decide) (by simp [inp]) _
  have nd : Shape d.base 1 true := shape_put nb (by decide) (by simp [zero]) _
  have va : Invariants.arrayObject a := replace valid na
  have vb : Invariants.arrayObject b := replace va nb
  have vd : Invariants.arrayObject d := replace vb nd
  simp only [fill,Bind.bind]
  refine Exact.bind (mid := (h.set id base).set id a)
    (nonindex arrays (Heap.get_set ..) valid (by decide) idx rfl) ?_
  refine Exact.bind (mid := ((h.set id base).set id a).set id b)
    (nonindex arrays (Heap.get_set ..) va (by decide) inp rfl) ?_
  refine Exact.bind (mid := (((h.set id base).set id a).set id b).set id d)
    (below arrays (Heap.get_set ..) vb nb zero (by decide) rfl) ?_
  refine Exact.bind (mid := filled r s j t h id)
    (nonindex arrays (Heap.get_set ..) vd (by decide) (by decide +kernel) rfl) ?_
  exact Exact.done _ _ _

theorem array_iff (arrays : Arrays δ) (bare : NoCaptures tree)
    (range : j ≤ t ∧ t ≤ s.val.length) {o : Outcome ObjectId} :
    Runs δ h (regExpResultArray r s j ⟨t,[]⟩ tree false) f o ↔
      ∃ id, h.objects id = none ∧ f = filled r s j t h id ∧ o = .ok id := by
  have eq : regExpResultArray r s j ⟨t,[]⟩ tree false = Program.bind (arrayCreate r 1) (fill s j t) := by
    have valid : matchBounds s ⟨j,t⟩ = true := decide_eq_true range
    simp only [regExpResultArray,bare.count,bare.plain,bare.names,getMatchString,valid,
      List.length_nil,↓reduceIte,ite_eq_left (by decide : True ∧ 0 < 2^32-1),
      Bool.false_eq_true,Bind.bind,RegExpResults.makeGroups,Program.bind_assoc]
    rfl
  rw [eq,Conventions.steps_iff]
  constructor
  · rintro ⟨_,_,make,go⟩
    rw [ArrayInstances.create_iff,ite_eq_left (by decide)] at make
    obtain ⟨arr,free,rfl,eq⟩ := make
    cases eq
    exact ⟨arr,free,(fill_exact arrays _ _).mp go⟩
  · rintro ⟨arr,free,rfl,rfl⟩
    exact ⟨_,_,ArrayInstances.create_iff.mpr (by rw [ite_eq_left (by decide)]; exact ⟨arr,free,rfl,rfl⟩),
      (fill_exact arrays).run⟩


def recorded (h : Heap) (obj : ObjectId) (c : Cell) (slots : RegExp.Slots) (t : Nat) :=
  if needsIndex slots then h.set obj (update c (.ofInt t)) else h

private theorem saved (read : Data h obj c v true) (ordinary : RegExpInstances.OrdinaryMethods δ)
    {o : Outcome Unit} :
    save δ obj slots t h f o ↔ f = recorded h obj c slots t ∧ o = .ok () := by
  unfold save recorded
  split
  · rw [read.store ordinary,ite_eq_left rfl]
  · rfl

private theorem produced (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (ordinary : RegExpInstances.OrdinaryMethods δ) (arrays : Arrays δ)
    (found : c.regExp = some slots) (bare : NoCaptures slots.pattern)
    (flag : slots.flags.val.contains 100 = false) (range : slots.start s j ≤ t ∧ t ≤ s.val.length)
    (hit : first s slots (if needsIndex slots then i else 0) = .hit j ⟨t,[]⟩) :
    effect δ r .exec (.object obj) (.string s) h f out ↔
      ∃ arr, (recorded h obj c slots t).objects arr = none ∧
        f = filled r s (slots.start s j) t (recorded h obj c slots t) arr ∧ out = .ok (.object arr) := by
  rw [exec_string read.found found]
  have make : ∀ a b o, run δ (regExpResultArray r s (slots.start s j) ⟨t,[]⟩ slots.pattern false) a b o ↔
      ∃ arr, a.objects arr = none ∧ b = filled r s (slots.start s j) t a arr ∧ o = .ok arr :=
    fun _ _ _ => array_iff arrays bare range
  simp only [followed,read.numeric_exec ordinary small found,hit,settle,saved read ordinary,
    flag,make,success]
  simp [and_assoc,project]
  constructor
  · rintro ⟨_,_,⟨_,arr,fresh,rfl,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,fresh,rfl,rfl⟩
  · rintro ⟨arr,fresh,rfl,rfl⟩
    exact ⟨_,_,⟨_,arr,fresh,rfl,rfl,rfl⟩,rfl,rfl⟩

open Reentry (back restore)
open WeakConstructors (enter)

private theorem restore_result (h : Heap) (fn obj : ObjectId) (c : Cell) (slots : RegExp.Slots)
    (r : Realm) (s : JSString) (j t : Nat) (arr : ObjectId) :
    back (filled r s j t (recorded (enter h r fn) obj c slots t) arr) h.contexts =
      filled r s j t (recorded h obj c slots t) arr := by
  have base : back (recorded (enter h r fn) obj c slots t) h.contexts =
      recorded h obj c slots t := by unfold recorded; split <;> rfl
  simp only [filled,restore,base]

/-- Exact observation of the public exec call, including every write
in the result array. Both global/sticky and non-global/non-sticky
patterns are covered. No successful allocation or write is assumed. -/
theorem public_hit (entry : PromiseAudit.Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (bare : NoCaptures slots.pattern)
    (flag : slots.flags.val.contains 100 = false) (range : slots.start s j ≤ t ∧ t ≤ s.val.length)
    (hit : first s slots (if needsIndex slots then i else 0) = .hit j ⟨t,[]⟩) :
    Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out ↔
      ∃ arr, (recorded h obj c slots t).objects arr = none ∧
        f = filled r s (slots.start s j) t (recorded h obj c slots t) arr ∧
        out = .ok (.object arr) := by
  have live : Data (enter h r fn) obj c (.number (.ofInt i)) true :=
    ⟨read.found,read.ordinary,read.plain,read.desc⟩
  have heaps : (recorded (enter h r fn) obj c slots t).objects =
      (recorded h obj c slots t).objects := by unfold recorded; split <;> rfl
  rw [public_iff (op := .exec) entry]
  change ArrayPublic.observe r fn (effect dispatch r .exec (.object obj) (.string s)) h f out ↔ _
  cases out <;> simp only [ArrayPublic.observe,produced live small
    (RegExpInstances.ecma initial opts host policy) (TemplateAudit.ecma initial opts host policy)
    found bare flag range hit,heaps,reduceCtorEq,and_false,exists_false,false_and]
  constructor
  · rintro ⟨_,⟨arr,fresh,rfl,eq⟩,rfl⟩
    exact ⟨_,fresh,restore_result h fn obj c slots r s (slots.start s j) t arr,eq⟩
  · rintro ⟨arr,fresh,rfl,eq⟩
    exact ⟨_,⟨arr,fresh,rfl,eq⟩,(restore_result h fn obj c slots r s (slots.start s j) t arr).symm⟩

end Bare
end Ecma262.Runtime.RegExpExecAudit
