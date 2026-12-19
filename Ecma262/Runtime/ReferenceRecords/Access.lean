module

public import Ecma262.Runtime.ReferenceRecords.Effects

@[expose] public section

namespace Ecma262.Runtime.ReferenceRecords

def property (base raw : Value) (receiver : Option Value) (strict : Bool) : Operand :=
  .ref ⟨.property base (.inl raw) receiver,strict⟩

def privateRef (base : Value) (n : PrivateName) (receiver : Option Value) (strict : Bool) : Operand :=
  .ref ⟨.property base (.inr n) receiver,strict⟩

/-- A successful GetValue returns a value and leaves the same Reference
Record in scope. For public properties it has a possibly new
[[ReferencedName]], preserving [[Base]], [[ThisValue]] and [[Strict]]. -/
def get (δ : Dispatch) (r : Realm) (subject : Operand) : Effect (Value × Operand) :=
  match subject with
  | .value v => success (v,subject)
  | .ref ⟨.unresolved _,_⟩ => failure .referenceError
  | .ref ⟨.binding i n,s⟩ =>
    followed (fun h => EnvironmentRecords.Read δ h (i,n,s)) fun v => success (v,subject)
  | .ref ⟨.property base (.inr n) _,_⟩ =>
    followed (objectFor r base) fun o =>
    followed (run δ (privateGet o n)) fun v => success (v,subject)
  | .ref ⟨.property base (.inl raw) recv,s⟩ =>
    followed (objectFor r base) fun o =>
    followed (convert δ r raw) fun k =>
    followed (method δ o (.get k (recv.getD base))) fun v =>
      success (v,property base (keyValue k) recv s)

def valueOf (δ : Dispatch) (r : Realm) (x : Operand) : Effect Value :=
  followed (get δ r x) fun pair => success pair.1

def evaluateValue (δ : Dispatch) (r : Realm) (expr : Evaluation) : Effect Value :=
  followed (run δ expr) (valueOf δ r)

def status (strict ok : Bool) (result : α) : Effect α :=
  if !ok && strict then failure .typeError else success result

/-- The supplied Realm is the current Realm of the expression. For
unresolvable sloppy references the receiver is its global object. -/
def put (δ : Dispatch) (r : Realm) (subject : Operand) (value : Value) : Effect Unit :=
  match subject with
  | .value _ | .ref ⟨.unresolved _,true⟩ => failure .referenceError
  | .ref ⟨.unresolved n,false⟩ =>
    followed (method δ r.globalObject (.set (.str n) value (.object r.globalObject)))
      fun _ => success ()
  | .ref ⟨.binding i n,s⟩ => run δ (setMutableBinding i n value s)
  | .ref ⟨.property base (.inr n) _,_⟩ =>
    followed (objectFor r base) fun o => run δ (privateSet o n value)
  | .ref ⟨.property base (.inl raw) recv,s⟩ =>
    followed (objectFor r base) fun o =>
    followed (convert δ r raw) fun k =>
    followed (method δ o (.set k value (recv.getD base))) fun ok => status s ok ()

def initBinding (δ : Dispatch) (ref : Reference) (value : Value) : Effect Unit :=
  match ref.base with
  | .binding i n => run δ (initializeBinding i n value)
  | _ => unavailable

def delete (δ : Dispatch) (r : Realm) : Operand → Effect Bool
  | .value _ | .ref ⟨.unresolved _,false⟩ => success true
  | .ref ⟨.unresolved _,true⟩ | .ref ⟨.property _ (.inr _) _,_⟩ => unavailable
  | .ref ⟨.binding i n,_⟩ => run δ (deleteBinding i n)
  | .ref ⟨.property _ (.inl _) (some _),_⟩ => failure .referenceError
  | .ref ⟨.property base (.inl raw) none,s⟩ =>
    followed (objectFor r base) fun o =>
    followed (convert δ r raw) fun k =>
    followed (method δ o (.delete k)) fun ok => status s ok ok

variable {δ : Dispatch} {r : Realm}

theorem run_binding (i : EnvId) (n : JSString) (s : Bool) :
    run δ (getBindingValue i n s) = fun h => EnvironmentRecords.Read δ h (i,n,s) := by
  funext h final out
  exact propext EnvironmentRecords.read_value_iff

theorem run_get (x : Operand) : run δ (readOperand r x) = get δ r x := by
  rcases x with v|⟨(_|⟨i,n⟩|⟨base,raw|priv,recv⟩),s⟩
  all_goals
    simp only [readOperand,get,Bind.bind,pure,run_bind,run_done,run_raise,run_object,
      run_binding,run_key,run_invoke,property]

theorem run_value (x : Operand) : run δ (getValue r x) = valueOf δ r x := by
  simp only [getValue,valueOf,Bind.bind,pure,run_bind,run_get,run_done]

theorem run_eval (expr : Evaluation) : run δ (evalValue r expr) = evaluateValue δ r expr := by
  simp only [evalValue,evaluateValue,Bind.bind,run_bind,run_value]

theorem run_status (s ok : Bool) (result : α) :
    run δ (if !ok && s then Program.raise .typeError else Program.done result) = status s ok result := by
  unfold status
  split
  · exact run_raise _
  · exact run_done _

theorem run_put (x : Operand) (v : Value) : run δ (putValue r x v) = put δ r x v := by
  rcases x with v|⟨(_|⟨i,n⟩|⟨base,raw|priv,recv⟩),s⟩
  · exact run_raise _
  · cases s with
    | true => exact run_raise _
    | false =>
      simp only [putValue,put,set,Bind.bind,Bool.false_eq_true,ite_false,run_bind,run_invoke]
      congr 1
      funext ok
      cases ok <;> exact run_done _
  · rfl
  · simp only [putValue,put,Bind.bind,pure,run_bind,run_object,run_key,run_invoke,run_status]
  · simp only [putValue,put,Bind.bind,run_bind,run_object]

theorem run_initialize (ref : Reference) (v : Value) :
    run δ (initializeReferencedBinding ref v) = initBinding δ ref v := by
  rcases ref with ⟨(_|_|_),_⟩ <;> first | exact run_missing | rfl

theorem run_delete (x : Operand) : run δ (deleteOperand r x) = delete δ r x := by
  rcases x with v|⟨(_|⟨i,n⟩|⟨base,raw|priv,recv⟩),s⟩
  · exact run_done _
  · cases s
    · exact run_done _
    · exact run_missing
  · rfl
  · cases recv with
    | some receiver => exact run_raise _
    | none =>
      simp only [deleteOperand,delete,Bind.bind,pure,run_bind,run_object,run_key,run_invoke]
      congr 1
      funext o
      congr 1
      funext k
      congr 1
      funext ok
      cases ok <;> cases s <;> first | exact run_done _ | exact run_raise _
  · exact run_missing

end Ecma262.Runtime.ReferenceRecords
