module

public import Ecma262.Runtime.ArrayJoin.Holes
public import Ecma262.Runtime.StandardConstructors.Generic.Receivers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}


open TemplateAudit (Exact)
open StandardConstructors.Generic (sized size)
open WeakConstructors (enter)
open Flatten (Installed publicCall)
variable {base : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {w : Bool}
local notation "dispatch" => ecmaDispatch base opts host policy

theorem unindexed (found : h.objects o = some (sized n w)) : Unindexed dispatch h o := by
  intro i s render z out
  have absent := (size n w).2.2.2 _ (DestructuringAudit.Fresh.not_length render)
  exact lookup found rfl rfl absent _

/-- A generic receiver whose only property is a numeric length.
Its length can be larger than the largest Array length. -/
theorem snapshot (found : h.objects o = some (sized n w)) (small : n < 2^53) :
    Exact dispatch h (ArrayFn.receiver r (.object o)) h (o,n) := by
  have read : Exact dispatch h (get o lengthKey) h (.number (.ofInt n)) :=
    ProxyAudit.exact_data found ⟨rfl,fun _ => rfl⟩ (size n w).2.2.1 _
  obtain ⟨m,eq⟩ := Index.representable n (Nat.le_of_lt small)
  have bits : (Number.ofInt n).intForBits = (n:Int) := by
    rw [Index.exact_integer eq,Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
    rfl
  have integer : toIntegerOrInfinity r.options (.number (Number.ofInt n)) = .done (.finite n) := by
    rw [Index.exact_integer eq] at bits ⊢
    exact congrArg (fun z => Eval.done (Extended.finite z)) bits
  have clipped : toLength r.options (.number (Number.ofInt n)) = .done (Number.ofInt n) := by
    rw [toLength,integer]
    change Eval.done (Number.ofInt ↑(min (2^53-1) (Int.ofNat n).toNat)) = _
    rw [Nat.min_eq_right (show (Int.ofNat n).toNat ≤ 2^53-1 from (by omega : n ≤ 2^53-1))]
    rfl
  have len : Exact dispatch h (lengthOfArrayLike r o) h n := by
    apply Exact.bind read
    rw [clipped]
    change Exact _ _ (.done (Number.ofInt n).intForBits.toNat) _ _
    rw [bits]
    exact Exact.done _ _ _
  exact Exact.bind (f := fun x => .done (o,x)) len (.done _ _ _)

def output (n : Nat) (sep : JSString) (h final : Heap) (out : Outcome Value) : Prop :=
  final = h ∧ ∃ s : JSString,
    s.val = (List.replicate (n-1) sep.val).flatten ∧ out = .ok (.string s)

theorem empty_fields (missing : Unindexed δ h o) :
    result δ r o n sep name h final out ↔ output n sep h final out := by
  rw [result,← run_indexed]
  simp only [followed,run,blank_result missing,success,output]
  constructor
  · rintro (⟨_,_,⟨rfl,_,_,eq⟩,rfl,rfl⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    exact ⟨rfl,_,by assumption,rfl⟩
  · rintro ⟨rfl,s,units,rfl⟩
    exact .inl ⟨_,s,⟨rfl,s,units,rfl⟩,rfl,rfl⟩

private theorem receiver (found : h.objects o = some (sized n w)) (small : n < 2^53)
    (k : ObjectId × Nat → Effect Value) :
    followed (ArrayPublic.receiver dispatch r (.object o)) k h final out ↔
      k (o,n) h final out := by
  rw [← ArrayPublic.run_receiver]
  simp only [followed,run,snapshot found small _ _]
  constructor
  · rintro (⟨_,_,⟨rfl,eq⟩,tail⟩ | ⟨_,⟨_,eq⟩,_⟩) <;> cases eq
    exact tail
  · exact fun tail => .inl ⟨_,_,⟨rfl,rfl⟩,tail⟩

theorem sparse_join (found : h.objects o = some (sized n w)) (small : n < 2^53) :
    join dispatch r (.object o) (.string sep) h final out ↔ output n sep h final out := by
  rw [join,receiver found small]
  change followed (success sep) _ h final out ↔ _
  rw [followed_success,empty_fields (unindexed found)]

theorem sparse_locale (found : h.objects o = some (sized n w)) (small : n < 2^53) :
    locale dispatch r (.object o) h final out ↔ output n r.localizedListSeparator h final out := by
  rw [locale,receiver found small]
  exact empty_fields (unindexed found)


private theorem observe_output {fn : ObjectId} {sem : Effect Value}
    (exactly : ∀ z res, sem (enter h r fn) z res ↔ output n sep (enter h r fn) z res) :
    ArrayPublic.observe r fn sem h final out ↔ output n sep h final out := by
  cases out with
  | ok v =>
    simp only [ArrayPublic.observe,exactly,output]
    constructor
    · rintro ⟨_,⟨rfl,s,units,eq⟩,rfl⟩
      exact ⟨rfl,_,units,eq⟩
    · rintro ⟨rfl,s,units,eq⟩
      exact ⟨_,⟨rfl,_,units,eq⟩,rfl⟩
  | error e => simp [ArrayPublic.observe,exactly,output]

theorem public_sparse_join (ins : Installed r h)
    (found : h.objects o = some (sized n w)) (small : n < 2^53) :
    Runs dispatch h (publicCall r (lit "join") (.object o) (.string sep :: args)) final out ↔
    output n sep h final out := by
  obtain ⟨fn,_,actual⟩ := public_join (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o) (.string sep :: args)
  rw [actual]
  exact observe_output fun _ _ => sparse_join (h := enter h r fn) found small

theorem public_sparse_locale (ins : Installed r h)
    (found : h.objects o = some (sized n w)) (small : n < 2^53) :
    Runs dispatch h (publicCall r (lit "toLocaleString") (.object o) args) final out ↔
    output n r.localizedListSeparator h final out := by
  obtain ⟨fn,_,actual⟩ := public_locale (base := base) (opts := opts) (host := host)
    (policy := policy) ins (.object o) args
  rw [actual]
  exact observe_output fun _ _ => sparse_locale (h := enter h r fn) found small

theorem output_iff :
    (∃ z res, output n sep h z res) ↔ (n-1) * sep.val.length < 2^53 := by
  have length : (List.replicate (n-1) sep.val).flatten.length = (n-1) * sep.val.length := by
    simp [List.length_flatten,List.sum_replicate_nat]
  rw [← length]
  constructor
  · rintro ⟨_,_,_,s,units,_⟩
    rw [← units]
    exact s.property
  · exact fun fit => ⟨h,_,rfl,⟨_,fit⟩,rfl,rfl⟩

/-- The algorithm asks for a string outside the language type when
the separators alone overflow. No exception step is given there. -/
theorem public_bound (ins : Installed r h)
    (found : h.objects o = some (sized n w)) (small : n < 2^53) :
    (∃ z res, Runs dispatch h (publicCall r (lit "join") (.object o)
      (.string sep :: args)) z res) ↔ (n-1) * sep.val.length < 2^53 := by
  simp only [public_sparse_join ins found small,output_iff]

end Ecma262.Runtime.ArrayJoin
