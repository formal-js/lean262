module

public import Ecma262.Runtime.PatternAudit.Search

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PatternAudit
open RegExp RegExpReplaceAudit RegExpInstances ReferenceRecords TemplateAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r : Realm} {h final : Heap} {obj arr : ObjectId}
  {c : Cell} {s : JSString} {slots : Slots} {i j : Nat} {result : MatchResult}

private theorem read_index (methods : OrdinaryMethods δ) (live : h.objects obj = some c)
    (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none) {w : Bool} {value : Value}
    (own : c.base.own RegExpInstances.indexKey = some (index value w)) :
    Exact δ h (Runtime.get obj RegExpInstances.indexKey) h value := by
  have read : Exact δ h (invoke obj (.own RegExpInstances.indexKey)) h (some (index value w)) := by
    intro last out
    rw [← own,StringInstances.invoke_iff (p := .done (c.base.own RegExpInstances.indexKey))
      live (methods _ _ _ _ ordinary plain)]
    exact Exact.done _ _ _ _ _
  intro last out
  unfold Runtime.get
  rw [StringInstances.invoke_iff (p := ordinaryGet obj RegExpInstances.indexKey (.object obj))
    live (methods _ _ _ _ ordinary plain)]
  have ex : Exact δ h (ordinaryGet obj RegExpInstances.indexKey (.object obj)) h value :=
    Exact.bind read (.done _ _ _)
  exact ex _ _

/-- Reading any representable integer lastIndex from the ordinary data
property gives exactly that index and leaves the complete heap untouched. -/
theorem read_length (methods : OrdinaryMethods δ) (live : h.objects obj = some c)
    (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none) {w : Bool}
    (own : c.base.own RegExpInstances.indexKey = some (index (.number (.ofInt i)) w))
    (safe : i < 2^53) :
    readLength δ r obj (key "lastIndex") h final (.ok j) ↔ final = h ∧ j = i := by
  obtain ⟨_,eq⟩ := Index.representable i (Nat.le_of_lt safe)
  have bits : (Number.ofInt i).intForBits = (i:Int) := by
    rw [Index.exact_integer eq,Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
    rfl
  have int : toIntegerOrInfinity r.options (.number (Number.ofInt i)) = .done (.finite i) := by
    rw [Index.exact_integer eq] at bits ⊢
    exact congrArg (fun z => Eval.done (Extended.finite z)) bits
  have len : toLength r.options (.number (Number.ofInt i)) = .done (Number.ofInt i) := by
    rw [toLength,int]
    change Eval.done (Number.ofInt ↑(min (2^53-1) (Int.ofNat i).toNat)) = _
    rw [Nat.min_eq_right (show (Int.ofNat i).toNat ≤ 2^53-1 from (by omega : i ≤ 2^53-1))]
    rfl
  have ex : Exact δ h (do
      let v ← Runtime.get obj (key "lastIndex")
      return (← interpret (toLength r.options v)).intForBits.toNat) h i := by
    apply Exact.bind (read_index methods live ordinary plain own)
    rw [len]
    change Exact _ _ (.done (Number.ofInt i).intForBits.toNat) _ _
    rw [bits]; exact .done _ _ _
  rw [←run_length,ReferenceRecords.run, ex]
  simp

theorem ordinary_iff (methods : OrdinaryMethods δ) (live : h.objects obj = some c)
    (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none) {w : Bool}
    (own : c.base.own RegExpInstances.indexKey = some (index (.number (.ofInt i)) w))
    (safe : i < 2^53) (stored : c.regExp = some slots) :
    Runs δ h (regExpBuiltinExec r obj s) final (.ok (some arr)) ↔
      Done δ r obj s slots (if needsIndex slots then i else 0) h final arr := by
  rw [builtin_iff]
  constructor
  · rintro ⟨j,mid,cell,slot,read,found,data,done⟩
    obtain ⟨rfl,rfl⟩ := (read_length methods live ordinary plain own safe).mp read
    rw [live] at found
    cases found
    rw [stored] at data
    cases data
    exact done
  · exact fun done => ⟨i,h,c,slots,(read_length methods live ordinary plain own safe).mpr
      ⟨rfl,rfl⟩,live,stored,done⟩

/-- No normal Array result exists when the reported start of the whole
match would follow its end. This is not an ordinary failed attempt. -/
theorem reversed_no_array (methods : OrdinaryMethods δ) (live : h.objects obj = some c)
    (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none) {w : Bool}
    (own : c.base.own RegExpInstances.indexKey = some (index (.number (.ofInt i)) w))
    (stored : c.regExp = some slots) (used : needsIndex slots = true)
    (eq : RegExp.matchAt slots s i = some (some result)) (reversed : result.stop < slots.start s i) :
    ¬ Runs δ h (regExpBuiltinExec r obj s) final (.ok (some arr)) := by
  obtain ⟨witness⟩ := hit eq
  have safe := Nat.lt_of_le_of_lt witness.valid s.property
  rw [ordinary_iff methods live ordinary plain own safe stored,ite_eq_left used]
  rintro ⟨j,res,mid,tried,_,ran⟩
  obtain ⟨rfl,rfl⟩ := tried.first eq
  exact Nat.not_le_of_gt reversed (published ran).ordered


private theorem hit_forces_array {v : Nat ⊕ Option ObjectId}
    (eq : RegExp.matchAt slots s i = some (some result))
    (step : search δ r obj s slots i h final (.ok v)) : ∃ a, v = .inr (some a) := by
  obtain ⟨w⟩ := hit eq
  rw [search, ite_eq_right (Nat.not_lt.mpr w.valid)] at step
  obtain ⟨_,seen,⟨ans,matched,_,e⟩,next⟩ := followed_ok.mp step
  rw [eq] at matched
  cases matched
  cases e
  obtain ⟨_,_,_,tail⟩ := followed_ok.mp next
  obtain ⟨_,a,_,_,e⟩ := followed_ok.mp tail
  exact ⟨a,Except.ok.inj e⟩

theorem reversed_no_success (methods : OrdinaryMethods δ) (live : h.objects obj = some c)
    (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none) {w : Bool}
    (own : c.base.own RegExpInstances.indexKey = some (index (.number (.ofInt i)) w))
    (stored : c.regExp = some slots) (used : needsIndex slots = true)
    (eq : RegExp.matchAt slots s i = some (some result)) (reversed : result.stop < slots.start s i)
    (out : Option ObjectId) : ¬ Runs δ h (regExpBuiltinExec r obj s) final (.ok out) := by
  cases out with
  | some arr => exact reversed_no_array methods live ordinary plain own stored used eq reversed
  | none =>
    obtain ⟨witness⟩ := hit eq
    have safe := Nat.lt_of_le_of_lt witness.valid s.property
    intro bad
    change run _ _ _ _ _ at bad
    rw [run_intrinsic,intrinsic] at bad
    obtain ⟨mid,_,read,rest⟩ := followed_ok.mp bad
    obtain ⟨rfl,rfl⟩ := (read_length methods live ordinary plain own safe).mp read
    obtain ⟨_,_,⟨_,found,_,e⟩,_,data,steps⟩ := followed_ok.mp rest
    cases e
    rw [live] at found
    cases found
    rw [stored] at data
    cases data
    rw [ite_eq_left used] at steps
    cases steps with
    | stop last => obtain ⟨_,bad⟩ := hit_forces_array eq last; cases bad
    | next first _ => obtain ⟨_,bad⟩ := hit_forces_array eq first; cases bad

end Ecma262.Runtime.PatternAudit
