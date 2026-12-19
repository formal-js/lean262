module

public import Ecma262.Runtime.FunctionInvoke.Instance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionInvoke
open ReferenceRecords
open RegExpReplaceAudit (decimalKey run_decimal readKey readLength run_length length_bound)
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {fn o obj proto target : ObjectId} {args xs : List Value}
  {v x y recv value array ctor : Value} {n i : Nat}
  {c : Cell} {e reason : Abrupt}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FunctionPrototype (Link Installed Op publicCall observed installed)
open WeakConstructors (enter)
open CollectionAbrupt (Published)

open ComparisonAudit

/-- A missing or nullish @@hasInstance on the current receiver,
followed by examination of its callable and bound slots *after*
the lookup. Previous getters may have mutated this object. -/
def Hop (δ : Dispatch) (r : Realm) (o : ObjectId) (h : Heap)
    (target : ObjectId) (mid : Heap) :=
  lookup δ r o h mid (.ok none) ∧ ∃ c recv args,
    mid.objects o = some c ∧ c.callable = true ∧ c.flavor = .bound target recv args

inductive Hops (δ : Dispatch) (r : Realm) :
    ObjectId → Heap → ObjectId → Heap → Prop where
  | stop {o : ObjectId} {h : Heap} : Hops δ r o h o h
  | more {o : ObjectId} {h : Heap} (step : Hop δ r o h next m) (rest : Hops δ r next m last f) :
      Hops δ r o h last f

private theorem no_hop {s : State} :
    ¬search δ o v h mid (.ok (.inl s)) := by
  cases v <;> simp [search,followed_ok,success]

private theorem ordinary_hop :
    ordinary δ o v c h mid (.ok (.inl (.object target,true))) ↔
      h = mid ∧ ∃ recv args, c.flavor = .bound target recv args := by
  unfold ordinary
  cases eq : c.flavor <;> simp [no_hop,success,eq_comm]

theorem hop_iff :
    inspect δ r v (.object o,true) h mid (.ok (.inl (.object target,true))) ↔
      Hop δ r o h target mid := by
  rw [inspect,consult,followed_ok]
  constructor
  · rintro ⟨m,_|hook,got,step⟩
    · simp only [fallback,slot,followed_ok,success,objectSlot,Except.ok.injEq] at step
      obtain ⟨_,_,⟨_,_,⟨c,found,rfl,eq⟩,rfl,rfl⟩,tail⟩ := step
      cases eq
      rename_i start cell
      cases call : cell.callable with
      | false => simp [call,ReferenceRecords.failure] at tail
      | true =>
        simp only [call,ite_true,expectObject,followed_success,object_at found] at tail
        obtain ⟨rfl,recv,args,flavor⟩ := ordinary_hop.mp tail
        exact ⟨got,_,recv,args,found,call,flavor⟩
    · simp [followed_ok,success] at step
  · rintro ⟨got,c,recv,args,found,call,eq⟩
    refine ⟨mid,none,got,?_⟩
    simp only [fallback,callable_at found,call,ite_true,expectObject,followed_success,
      object_at found,ordinary,eq]
    exact ⟨rfl,rfl⟩

/-- The final iteration returns or throws. A repeated identity is
permitted, but an infinite chain alone gives no completed derivation. -/
def Last (δ : Dispatch) (r : Realm) (v : Value) (o : ObjectId) : Effect Bool :=
  fun h final out => match out with
    | .ok b => inspect δ r v (.object o,true) h final (.ok (.inr b))
    | .error e => inspect δ r v (.object o,true) h final (.error e)

theorem chain_iff :
    custom δ r o v h final out ↔
      ∃ last m, Hops δ r o h last m ∧ Last δ r v last m final out := by
  rw [← operator]
  constructor
  · intro it
    generalize eq : (Value.object o,true) = s at it
    induction it generalizing o with
    | abrupt step => cases eq; exact ⟨_,_,.stop,step⟩
    | result step => cases eq; exact ⟨_,_,.stop,step⟩
    | bound step _ ih =>
      cases eq
      obtain ⟨_,_,rest,done⟩ := ih rfl
      exact ⟨_,_,.more (hop_iff.mp step) rest,done⟩
  · rintro ⟨last,m,steps,done⟩
    induction steps with
    | stop =>
      cases out
      · exact .abrupt done
      · exact .result done
    | more step _ ih => exact .bound (hop_iff.mpr step) (ih done)

end Ecma262.Runtime.FunctionInvoke
