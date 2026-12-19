module

public import Ecma262.Runtime.ObjectBuiltins

@[expose] public section

namespace Ecma262.Runtime

def privateElementFind (c : Cell) (name : PrivateName) : Option PrivateElement :=
  c.privateElements.lookup name

def hostEnsureCanAddPrivateElement (obj : ObjectId) : Program Unit := do
  if let .hostExotic := (← read obj).flavor then Program.issue (.hostEnsure obj)

def addPrivate (r : Realm) (obj : ObjectId) (name : PrivateName)
    (element : PrivateElement) : Program Unit := do
  if r.browser then hostEnsureCanAddPrivateElement obj
  let c ← read obj
  if (privateElementFind c name).isSome then return ← .raise .typeError
  write obj { c with privateElements := c.privateElements ++ [(name,element)] }

def privateFieldAdd (r : Realm) (obj : ObjectId) (name : PrivateName) (v : Value) :=
  addPrivate r obj name (.field v)

def privateMethodOrAccessorAdd (r : Realm) (obj : ObjectId) (name : PrivateName)
    (method : PrivateMethod) := addPrivate r obj name (.nonField method)

def privateGet (obj : ObjectId) (name : PrivateName) : Program Value := do
  match privateElementFind (← read obj) name with
  | some (.field value) | some (.nonField (.method value)) => return value
  | some (.nonField (.accessor (some getter) _)) => call (.object getter) (.object obj)
  | _ => .raise .typeError

def replacePrivateField (name : PrivateName) (v : Value) :
    List (PrivateName × PrivateElement) → List (PrivateName × PrivateElement)
  | [] => []
  | (n,e) :: rest =>
    if n = name then (n,.field v) :: rest else (n,e) :: replacePrivateField name v rest

def privateSet (obj : ObjectId) (name : PrivateName) (v : Value) : Program Unit := do
  let c ← read obj
  match privateElementFind c name with
  | some (.field _) =>
    write obj { c with privateElements := replacePrivateField name v c.privateElements }
  | some (.nonField (.accessor _ (some setter))) =>
    let _ ← call (.object setter) (.object obj) [v]
  | _ => .raise .typeError

def defineField (r : Realm) (obj : ObjectId) (field : ClassFieldDefinition) : Program Unit := do
  let value ← match field.initializer with
    | some fn => call (.object fn) (.object obj)
    | none => pure Value.undefined
  match field.name with
  | .inr name => privateFieldAdd r obj name value
  | .inl k => createDataPropertyOrThrow obj k value

def initializeInstanceElements (r : Realm) (obj ctor : ObjectId) : Program Unit := do
  for (name,method) in (← read ctor).privateMethods do
    privateMethodOrAccessorAdd r obj name method
  for field in (← read ctor).fields do defineField r obj field

def currentContext : Program ExecutionContext := do
  required (← Program.issue .contexts).head?

def makePrivateReference (base : Value) (identifier : JSString) : Program Reference := do
  let env ← required (← currentContext).privateEnv
  let name ← required (env.resolve identifier)
  return ⟨.property base (.inr name) none,true⟩

theorem private_method_readonly (δ : Dispatch) (h : Heap) (obj : ObjectId) (n : PrivateName)
    (found : h.objects obj = some c) (method : privateElementFind c n = some (.nonField (.method x)))
    (v : Value) : Runs δ h (privateSet obj n v) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind, method]
  exact .done

theorem private_get_missing (δ : Dispatch) (h : Heap) (obj : ObjectId) (n : PrivateName)
    (found : h.objects obj = some c) (missing : privateElementFind c n = none) :
    Runs δ h (privateGet obj n) h (.error (.fault .typeError)) := by
  refine .step (.read found) ?_
  simp only [Program.bind, missing]
  exact .done

theorem replace_private_reads_back (xs : List (PrivateName × PrivateElement)) (n : PrivateName)
    (v : Value) (found : xs.lookup n = some (.field old)) :
    (replacePrivateField n v xs).lookup n = some (.field v) := by
  induction xs with
  | nil => simp at found
  | cons x xs ih =>
    rcases x with ⟨m,e⟩
    by_cases same : m = n
    · subst m; simp [replacePrivateField]
    · have ne : (n == m) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [replacePrivateField, List.lookup, same, ne] at found ⊢
      exact ih found

end Ecma262.Runtime
