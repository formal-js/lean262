module

public import Ecma262.Runtime.Descriptor

@[expose] public section

namespace Ecma262.Runtime

def proxyCreate (target handler : Value) : Program ObjectId := do
  let .object t := target | .raise .typeError
  let .object h := handler | .raise .typeError
  let c ← read t
  alloc { base := Ordinary.create none, flavor := .proxy (some (t,h)),
          callable := c.callable, constructor := c.callable && c.constructor }

def validateNonRevokedProxy (slots : Option (ObjectId × ObjectId)) :
    Program (ObjectId × ObjectId) :=
  match slots with | none => .raise .typeError | some p => .done p

namespace Proxy
structure Trap where
  r : Realm
  target : ObjectId
  handler : ObjectId
  fn : ObjectId

def Trap.run (t : Trap) (args : List Value) :=
  call (.object t.fn) (.object t.handler) (.object t.target :: args)
def Trap.test (t : Trap) (args : List Value) : Program Bool := do
  return (← t.run args).toBoolean t.r.options.web

def trap (r : Realm) (target handler : ObjectId) (name : Key) (fallback : Method α)
    (body : Trap → Program α) : Program α := do
  let some f ← getMethod r (.object handler) name | invoke target fallback
  body ⟨r,target,handler,f⟩

def checkProto (t : Trap) (p : Option ObjectId) : Program Unit := do
  unless ← isExtensible t.target do
    if p ≠ (← invoke t.target .getProto) then .raise .typeError

def getProto (t : Trap) : Program (Option ObjectId) := do
  let p ← asProto (← t.run [])
  checkProto t p
  return p

def setProto (p : Option ObjectId) (t : Trap) : Program Bool := do
  unless ← t.test [protoValue p] do return false
  checkProto t p
  return true

def extensible (t : Trap) : Program Bool := do
  let b ← t.test []
  if b ≠ (← isExtensible t.target) then return ← .raise .typeError
  return b

def prevent (t : Trap) : Program Bool := do
  let b ← t.test []
  if b then
    if ← isExtensible t.target then return ← .raise .typeError
  return b

def canHide (o : ObjectId) (current : Option Property) : Program Unit := do
  if let some p := current then
    unless p.configurable do return ← .raise .typeError
    unless ← isExtensible o do .raise .typeError

def forbiddenFreeze (p : Property) (d : Descriptor) : Bool :=
  match p.fields,d.fields with
  | .data _ true, .data _ (some false) => !p.configurable
  | _,_ => false

def own (k : Key) (t : Trap) : Program (Option Property) := do
  let result ← t.run [keyValue k]
  if result.kind ≠ .object ∧ result ≠ .undefined then return ← .raise .typeError
  let old ← invoke t.target (.own k)
  if result = .undefined then
    canHide t.target old
    return none
  let ext ← isExtensible t.target
  let p := (← toPropertyDescriptor t.r result).complete
  let d := fullDescriptor p
  unless d.compatible ext old do return ← .raise .typeError
  if !p.configurable then
    let some previous := old | return ← .raise .typeError
    if previous.configurable || forbiddenFreeze previous d then return ← .raise .typeError
  return some p

def defineOwn (k : Key) (d : Descriptor) (t : Trap) : Program Bool := do
  let value ← fromPropertyDescriptor t.r (some d)
  unless ← t.test [keyValue k,value] do return false
  let old ← invoke t.target (.own k)
  let ext ← isExtensible t.target
  let nonconfig := d.configurable == some false
  match old with
  | none => if !ext || nonconfig then return ← .raise .typeError
  | some p =>
    unless d.compatible ext old do return ← .raise .typeError
    if (nonconfig && p.configurable) || forbiddenFreeze p d then return ← .raise .typeError
  return true

def has (k : Key) (t : Trap) : Program Bool := do
  let b ← t.test [keyValue k]
  if !b then canHide t.target (← invoke t.target (.own k))
  return b

def validGet (result : Value) : Option Property → Bool
  | some ⟨.data v false,_,false⟩ => result.sameValue v
  | some ⟨.accessor none _,_,false⟩ => result == .undefined
  | _ => true

def validSet (v : Value) : Option Property → Bool
  | some ⟨.data old false,_,false⟩ => v.sameValue old
  | some ⟨.accessor _ none,_,false⟩ => false
  | _ => true

def get (k : Key) (receiver : Value) (t : Trap) : Program Value := do
  let result ← t.run [keyValue k,receiver]
  unless validGet result (← invoke t.target (.own k)) do return ← .raise .typeError
  return result

def set (k : Key) (v receiver : Value) (t : Trap) : Program Bool := do
  unless ← t.test [keyValue k,v,receiver] do return false
  unless validSet v (← invoke t.target (.own k)) do return ← .raise .typeError
  return true

def delete (k : Key) (t : Trap) : Program Bool := do
  unless ← t.test [keyValue k] do return false
  canHide t.target (← invoke t.target (.own k))
  return true

def validKeys (ext : Bool) (result target locked : List Key) : Bool :=
  locked.all (fun k => result.contains k) &&
    (ext || (target.all (fun k => result.contains k) && result.all (fun k => target.contains k)))

def ownKeys (t : Trap) : Program (List Key) := do
  let result ← createListFromArrayLike t.r (← t.run []) asKey
  unless result.Nodup do return ← .raise .typeError
  let ext ← isExtensible t.target
  let keys ← invoke t.target .ownKeys
  let locked ← keys.filterM fun k => do
    return (← invoke t.target (.own k)).any (!·.configurable)
  unless validKeys ext result keys locked do return ← .raise .typeError
  return result

def applyTrap (recv : Value) (args : List Value) (t : Trap) : Program Value := do
  t.run [recv,.object (← createArrayFromList t.r args)]

def constructTrap (args : List Value) (nt : ObjectId) (t : Trap) : Program ObjectId := do
  let result ← t.run [.object (← createArrayFromList t.r args),.object nt]
  let .object o := result | .raise .typeError
  return o

def active (r : Realm) (target handler : ObjectId) : Method α → Program α
  | .getProto => trap r target handler (key "getPrototypeOf") .getProto getProto
  | .setProto p => trap r target handler (key "setPrototypeOf") (.setProto p) (setProto p)
  | .extensible => trap r target handler (key "isExtensible") .extensible extensible
  | .prevent => trap r target handler (key "preventExtensions") .prevent prevent
  | .own k => trap r target handler (key "getOwnPropertyDescriptor") (.own k) (own k)
  | .defineOwn k d => trap r target handler (key "defineProperty") (.defineOwn k d) (defineOwn k d)
  | .has k => trap r target handler (key "has") (.has k) (has k)
  | .get k recv => trap r target handler (key "get") (.get k recv) (get k recv)
  | .set k v recv => trap r target handler (key "set") (.set k v recv) (set k v recv)
  | .delete k => trap r target handler (key "deleteProperty") (.delete k) (delete k)
  | .ownKeys => trap r target handler (key "ownKeys") .ownKeys ownKeys
  | .call recv args => trap r target handler (key "apply") (.call recv args) (applyTrap recv args)
  | .construct args nt =>
    trap r target handler (key "construct") (.construct args nt) (constructTrap args nt)
  | .isArray => invoke target .isArray
  | .protoCycle _ => .done false

def body (r : Realm) (o : ObjectId) (c : Cell) (slots : Option (ObjectId × ObjectId))
    (m : Method α) : Option (Program α) :=
  match m with
  | .protoCycle target => some (protoCycle o c target)
  | method => some (do
    let (target,handler) ← validateNonRevokedProxy slots
    active r target handler method)

theorem frozen_get (v w : Value) (e : Bool) :
    validGet v (some ⟨.data w false,e,false⟩) = true ↔ v = w := by
  simp [validGet, Value.sameValue]
theorem frozen_set (v w : Value) (e : Bool) :
    validSet v (some ⟨.data w false,e,false⟩) = true ↔ v = w := by
  simp [validSet, Value.sameValue]
theorem closed_keys (result target locked : List Key)
    (h : validKeys false result target locked) : ∀ k, k ∈ result ↔ k ∈ target := by
  simp [validKeys,List.all_eq_true] at h
  exact fun k => ⟨h.2.2 k, h.2.1 k⟩
end Proxy

def revoke (fn : ObjectId) (c : Cell) (slot : Option ObjectId) : Program Value := do
  let some proxy := slot | return .undefined
  write fn { c with flavor := .revoker none }
  let obj ← read proxy
  write proxy { obj with flavor := .proxy none }
  return .undefined

def revokerBody (o : ObjectId) (c : Cell) (slot : Option ObjectId) : Method α → Option (Program α)
  | .call .. => some (revoke o c slot)
  | m => ordinaryBody o c m

def objectDispatch (r : Realm) : Dispatch where
  body := fun _ o c m =>
    match c.flavor with
    | .revoker slot => revokerBody o c slot m
    | .proxy slots => Proxy.body r o c slots m
    | .array => arrayBody r o c m
    | .string s => stringBody r o c s m
    | .immutablePrototype => immutableBody o c m
    | .bound f v args => boundBody o c f v args m
    | .moduleNamespace .. | .hostExotic | .mappedArguments _ | .unbackedTypedArray => none
    | .ordinary | .builtin _ | .function _ => ordinaryBody o c m

end Ecma262.Runtime
