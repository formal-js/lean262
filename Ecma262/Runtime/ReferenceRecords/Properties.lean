module

public import Ecma262.Runtime.ReferenceRecords.Access

@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

theorem classification (ref : Reference) :
    (ref.isProperty ↔ ∃ base name receiver, ref.base = .property base name receiver) ∧
    (ref.isUnresolvable ↔ ∃ n, ref.base = .unresolved n) ∧
    (ref.isSuper ↔ ∃ base name recv, ref.base = .property base name (some recv)) ∧
    (ref.isPrivate ↔ ∃ base p receiver, ref.base = .property base (.inr p) receiver) := by
  rcases ref with ⟨(_|_|⟨_,_|_,_|_⟩),_⟩ <;>
    simp [Reference.isProperty,Reference.isUnresolvable,Reference.isSuper,Reference.isPrivate]

theorem this_value (base : Value) (n : Value ⊕ PrivateName) (recv : Option Value) (s : Bool) :
    Reference.getThisValue ⟨.property base n recv,s⟩ rfl =
      match recv with | none => base | some actual => actual := by cases recv <;> rfl

variable {δ : Dispatch} {r : Realm} {h final : Heap} {base raw v : Value}
    {recv : Option Value} {s : Bool} {post : Operand}

theorem get_ok :
    Runs δ h (readOperand r (property base raw recv s)) final (.ok (v,post)) ↔
      ∃ boxed obj keyed k, objectFor r base h boxed (.ok obj) ∧
        convert δ r raw boxed keyed (.ok k) ∧
        method δ obj (.get k (recv.getD base)) keyed final (.ok v) ∧
        post = property base (keyValue k) recv s := by
  change run δ _ h final _ ↔ _
  rw [run_get]
  simp only [property,get,followed_ok,success,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨a,obj,box,b,k,key,_,_,read,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,box,key,read,rfl⟩
  · rintro ⟨a,obj,b,k,box,key,read,rfl⟩
    exact ⟨a,obj,box,b,k,key,final,v,read,rfl,rfl,rfl⟩

/-- The first failing operation determines both the abrupt completion
and the final heap. ToObject faults precede conversion of the raw key. -/
theorem get_error :
    Runs δ h (readOperand r (property base raw recv s)) final (.error err) ↔
      objectFor r base h final (.error err) ∨
      ∃ boxed obj, objectFor r base h boxed (.ok obj) ∧
        (convert δ r raw boxed final (.error err) ∨
          ∃ keyed k, convert δ r raw boxed keyed (.ok k) ∧
            method δ obj (.get k (recv.getD base)) keyed final (.error err)) := by
  change run δ _ h final _ ↔ _
  rw [run_get]
  simp [property,get,followed_error,success]

/-- The post-read key is reused as-is, including across arbitrary user
code between the read and write. The second ToObject remains present. -/
theorem cached_write
    (read : Runs δ h (readOperand r (property base raw recv s)) final (.ok (v,post))) :
    ∃ k, post = property base (keyValue k) recv s ∧
      ∀ value, run δ (putValue r post value) =
        followed (objectFor r base) (fun o =>
          followed (method δ o (.set k value (recv.getD base))) (fun ok => status s ok ())) := by
  obtain ⟨_,_,_,k,_,_,_,rfl⟩ := get_ok.mp read
  refine ⟨k,rfl,?_⟩
  intro value
  rw [run_put]
  simp only [property,put,normalized,followed_success]

theorem put_ok :
    Runs δ h (putValue r (property base raw recv s) v) final (.ok ()) ↔
      ∃ boxed obj keyed k result, objectFor r base h boxed (.ok obj) ∧
        convert δ r raw boxed keyed (.ok k) ∧
        method δ obj (.set k v (recv.getD base)) keyed final (.ok result) ∧
        (s = false ∨ result = true) := by
  change run δ _ h final _ ↔ _
  rw [run_put]
  simp only [property,put,followed_ok]
  constructor
  · rintro ⟨a,obj,box,b,k,key,last,ok,wrote,check⟩
    have info : final = last ∧ (s = false ∨ ok = true) := by
      cases s <;> cases ok <;> simp_all only [status,success,failure,Bool.not_true,
        Bool.not_false,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_true,ite_false,
        true_or,or_true,reduceCtorEq,and_false,and_true]
    cases info.1
    exact ⟨a,obj,b,k,ok,box,key,wrote,info.2⟩
  · rintro ⟨a,obj,b,k,ok,box,key,wrote,allowed⟩
    refine ⟨a,obj,box,b,k,key,final,ok,wrote,?_⟩
    rcases allowed with rfl|rfl
    · cases ok <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

theorem computed_key :
    run δ (evaluatePropertyAccessWithExpressionKey r base expr s) =
      followed (evaluateValue δ r expr) (fun name => success ⟨.property base (.inl name) none,s⟩) := by
  simp only [evaluatePropertyAccessWithExpressionKey,Bind.bind,pure,run_bind,run_done,run_eval]

theorem read_binding :
    Runs δ h (getValue r (.ref ⟨.binding i n,s⟩)) final out ↔
      EnvironmentRecords.Read δ h (i,n,s) final out := by
  change run δ _ h final _ ↔ _
  rw [run_value]
  simp only [valueOf,get,followed,success]
  constructor
  · rintro (⟨a,⟨w,operand⟩,(⟨b,u,run,rfl,eq⟩|⟨_,_,bad⟩),rfl,rfl⟩|⟨err,fail,rfl⟩)
    · cases eq; exact run
    · contradiction
    · rcases fail with ⟨_,_,_,_,bad⟩|⟨_,run,eq⟩
      · contradiction
      · cases eq; exact run
  · intro proof
    cases out with
    | ok value => exact .inl ⟨_,_,.inl ⟨_,_,proof,rfl,rfl⟩,rfl,rfl⟩
    | error err => exact .inr ⟨_,.inr ⟨_,proof,rfl⟩,rfl⟩

end Ecma262.Runtime.ReferenceRecords
