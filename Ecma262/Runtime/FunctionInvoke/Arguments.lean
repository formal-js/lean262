module

public import Ecma262.Runtime.RegExpReplaceAudit.Captures
public import Ecma262.Runtime.ArgumentAudit.Spread
public import Ecma262.Runtime.ComparisonAudit.Consequences
public import Ecma262.Runtime.ArrayPublic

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

/-- All decimal accesses are ordinary Gets, including holes. There is
no HasProperty branch, element filtering, or per-element coercion. -/
def atIndex (δ : Dispatch) (o : ObjectId) (i : Nat) : Effect Value :=
  fun h f out => ∃ k, Index.Spelling k i ∧ readKey δ o k h f out

def gather (δ : Dispatch) (o : ObjectId) : List Nat → Effect (List Value)
  | [] => success []
  | i :: is => followed (atIndex δ o i) fun v =>
    followed (gather δ o is) fun vs => success (v :: vs)

private def item (o : ObjectId) (i : Nat) : Program Value := do
  Program.done (← Runtime.get o (← indexKey i))

private theorem run_item (choice : NumericText.Choice) (safe : i < 2^53) :
    run δ (item o i) = atIndex δ o i := by
  simp only [item,Bind.bind,run_bind,run_decimal safe choice,Runtime.get,run_invoke,run_done,
    ArgumentAudit.followed_done]
  funext h f out
  apply propext
  simp only [atIndex,readKey,followed,decimalKey,Except.ok.injEq,reduceCtorEq]
  constructor
  · rintro (⟨_,_,⟨rfl,k,rfl,spell⟩,read⟩|⟨_,⟨_,_,bad,_⟩,_⟩)
    · exact ⟨_,spell,read⟩
    · contradiction
  · rintro ⟨k,spell,read⟩
    exact .inl ⟨_,k,⟨rfl,k,rfl,spell⟩,read⟩

private theorem loop (choice : NumericText.Choice) (is : List Nat) (bounded : ∀ i ∈ is, i < 2^53)
    (prior : List Value) :
    run δ (List.mapM.loop (item o) is prior) =
      followed (gather δ o is) fun vs => success (prior.reverse ++ vs) := by
  induction is generalizing prior with
  | nil => simp only [List.mapM.loop,pure,run_done,gather,followed_success,List.append_nil]
  | cons i is ih =>
    rw [List.mapM.loop]
    simp only [Bind.bind,run_bind,run_item choice (bounded i (.head _)),
      ih (fun j mem => bounded j (.tail _ mem)),gather,followed_assoc,followed_success,
      List.reverse_cons,List.append_assoc,List.singleton_append]

def arguments (δ : Dispatch) (r : Realm) : Value → Effect (List Value)
  | .object o => followed (readLength δ r o lengthKey) fun n => gather δ o (List.range n)
  | _ => failure .typeError

theorem run_list :
    run δ (createListFromArrayLike r array Program.done) = arguments δ r array := by
  cases array <;> first | exact run_raise _ | skip
  rename_i o
  have length : run δ (lengthOfArrayLike r o) = readLength δ r o lengthKey := run_length
  change run δ (Program.bind (lengthOfArrayLike r o) (fun n => (List.range n).mapM (item o))) = _
  rw [run_bind,length,arguments]
  funext h f out
  apply propext
  have eq {m : Heap} {n : Nat} (ok : readLength δ r o lengthKey h m (.ok n)) :
      run δ ((List.range n).mapM (item o)) = gather δ o (List.range n) := by
    rw [List.mapM,loop r.options.roundUp _ (fun i mem =>
      Nat.lt_trans (List.mem_range.mp mem) (length_bound ok))]
    simp only [List.reverse_nil,List.nil_append,ArgumentAudit.followed_done]
  refine or_congr ?_ Iff.rfl
  exact exists_congr fun m => exists_congr fun n => and_congr_right fun ok => by simp only [eq ok]

variable {is : List Nat}

theorem gather_cons :
    gather δ o (i :: is) h final (.ok xs) ↔
      ∃ m v vs, atIndex δ o i h m (.ok v) ∧ gather δ o is m final (.ok vs) ∧ xs = v :: vs := by
  simp only [gather,followed_ok,success,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,read,_,_,rest,rfl,rfl⟩; exact ⟨_,_,_,read,rest,rfl⟩
  · rintro ⟨m,v,vs,read,rest,rfl⟩; exact ⟨_,_,read,_,_,rest,rfl,rfl⟩

theorem gather_size (steps : gather δ o is h final (.ok xs)) : xs.length = is.length := by
  induction is generalizing h xs with
  | nil => cases Except.ok.inj steps.2; rfl
  | cons _ _ ih =>
    obtain ⟨_,_,_,_,rest,rfl⟩ := gather_cons.mp steps
    exact congrArg Nat.succ (ih rest)

theorem gather_failure :
    gather δ o is h final (.error e) ↔
      ∃ earlier i later m vs, is = earlier ++ i :: later ∧
        gather δ o earlier h m (.ok vs) ∧ atIndex δ o i m final (.error e) := by
  induction is generalizing h with
  | nil => simp [gather,success]
  | cons j js ih =>
    have split : gather δ o (j :: js) h final (.error e) ↔
        atIndex δ o j h final (.error e) ∨
        ∃ m v, atIndex δ o j h m (.ok v) ∧ gather δ o js m final (.error e) := by
      simp [gather,followed_error,success]
    rw [split]
    constructor
    · rintro (err|⟨_,_,ok,err⟩)
      · exact ⟨[],j,js,h,[],rfl,⟨rfl,rfl⟩,err⟩
      · obtain ⟨pre,i,rest,m,vs,rfl,reads,err⟩ := ih.mp err
        exact ⟨j :: pre,i,rest,m,_,rfl,gather_cons.mpr ⟨_,_,_,ok,reads,rfl⟩,err⟩
    · rintro ⟨_ | ⟨k,ks⟩,i,rest,m,vs,eq,reads,err⟩
      · cases eq
        cases reads.1
        exact .inl err
      · cases eq
        obtain ⟨_,_,_,read,tail,rfl⟩ := gather_cons.mp reads
        exact .inr ⟨_,_,read,ih.mpr ⟨ks,i,rest,m,_,rfl,tail,err⟩⟩

theorem arguments_ok :
    arguments δ r (.object o) h final (.ok xs) ↔
      ∃ m, readLength δ r o lengthKey h m (.ok xs.length) ∧ xs.length < 2^53 ∧
        gather δ o (List.range xs.length) m final (.ok xs) := by
  rw [arguments,followed_ok]
  constructor
  · rintro ⟨m,n,len,go⟩
    have size := (gather_size go).trans List.length_range
    rw [size]; exact ⟨_,len,length_bound len,go⟩
  · rintro ⟨_,len,_,go⟩; exact ⟨_,_,len,go⟩

theorem arguments_error :
    arguments δ r (.object o) h final (.error e) ↔
      readLength δ r o lengthKey h final (.error e) ∨
      ∃ m n prior i rest b vs, readLength δ r o lengthKey h m (.ok n) ∧
        List.range n = prior ++ i :: rest ∧ gather δ o prior m b (.ok vs) ∧
        i = vs.length ∧ i < n ∧ n < 2^53 ∧ atIndex δ o i b final (.error e) := by
  rw [arguments,followed_error]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨m,n,len,err⟩
    obtain ⟨prior,i,rest,b,vs,eq,read,thrown⟩ := gather_failure.mp err
    have loc : (List.range n)[prior.length]? = some i := by
      rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    have bound : prior.length < n := by
      simpa using (List.getElem?_eq_some_iff.mp loc).choose
    have atByte := Option.some.inj (loc.symm.trans (List.getElem?_range bound))
    exact ⟨m,n,prior,i,rest,b,vs,len,eq,read,atByte.trans (gather_size read).symm,
      atByte ▸ bound,length_bound len,thrown⟩
  · rintro ⟨_,_,_,_,_,_,_,len,eq,read,_,_,_,bad⟩
    exact ⟨_,_,len,gather_failure.mpr ⟨_,_,_,_,_,eq,read,bad⟩⟩

end Ecma262.Runtime.FunctionInvoke
