module

public import Ecma262.Runtime.Bindings
public import Ecma262.Runtime.ModuleResolution

@[expose] public section

namespace Ecma262.Runtime

/-- Namespace keys sort as sequences of UTF-16 code units. Even a name
which is an array index retains its position in this order. -/
def sortModuleExports (names : List JSString) : List JSString :=
  names.mergeSort (fun a b => decide (a.val ≤ b.val))

/-- Only symbol properties are stored in the ordinary property table.
String properties read through the module binding on every access. -/
def moduleNamespaceCell (r : Realm) (m : ModuleId) (exports : List JSString) : Cell :=
  let tag : Property := ⟨.data (.string (lit "Module")) false,false,false⟩
  let base := ((Ordinary.create none).put (.sym r.tagSymbol) tag).preventExtensions
  {base,flavor := .moduleNamespace m (sortModuleExports exports)}

def moduleNamespaceCreate (r : Realm) (m : ModuleId) (exports : List JSString) :
    Program ObjectId := do
  let obj ← alloc (moduleNamespaceCell r m exports)
  Program.issue (.cacheNamespace m obj)
  return obj

def unambiguousExportNames (m : ModuleId) : List JSString → Program (List JSString)
  | [] => pure []
  | name :: names => do
    let resolution ← Program.issue (.resolveExport m name)
    let tail ← unambiguousExportNames m names
    match resolution with
    | .binding _ => return name :: tail
    | .missing | .ambiguous => return tail

def getModuleNamespace (r : Realm) (m : ModuleId) : Program ObjectId := do
  if let some obj ← Program.issue (.moduleNamespace m) then return obj
  let names ← Program.issue (.exportedNames m)
  moduleNamespaceCreate r m (← unambiguousExportNames m names)

def moduleNamespaceGet (r : Realm) (m : ModuleId) (names : List JSString)
    (name : JSString) : Program Value := do
  unless names.contains name do return .undefined
  let .binding binding ← Program.issue (.resolveExport m name) | required none
  match binding.bindingName with
  | .namespaceObject => return .object (← getModuleNamespace r binding.target)
  | .named localName =>
    let some env ← Program.issue (.moduleEnv binding.target) | .raise .referenceError
    getBindingValue env localName true

def moduleNamespaceOwn (o : ObjectId) (names : List JSString) (name : JSString) :
    Program (Option Property) := do
  unless names.contains name do return none
  let value ← invoke o (.get (.str name) (.object o))
  return some ⟨.data value true,true,false⟩

/-- Although the current descriptor reports writable, a definition may
neither change its value nor turn off writability. An accessor record with
both fields absent is a generic descriptor. -/
def moduleNamespaceCompatible (value : Value) (d : Descriptor) : Bool :=
  if d.configurable == some true || d.enumerable == some false then false else
  match d.fields with
  | .accessor getFn setFn => getFn.isNone && setFn.isNone
  | .data _ (some false) => false
  | .data none _ => true
  | .data (some proposed) _ => proposed.sameValue value

def moduleNamespaceDefine (o : ObjectId) (name : JSString) (d : Descriptor) :
    Program Bool := do
  let some current ← invoke o (.own (.str name)) | return false
  let .data value _ := current.fields | required none
  return moduleNamespaceCompatible value d

def moduleNamespaceBody (r : Realm) (o : ObjectId) (c : Cell) (m : ModuleId)
    (names : List JSString) : Method α → Option (Program α)
  | .getProto => some (.done none)
  | .setProto p => some (.done p.isNone)
  | .extensible => some (.done false)
  | .prevent => some (.done true)
  | .own (.str name) => some (moduleNamespaceOwn o names name)
  | .defineOwn (.str name) d => some (moduleNamespaceDefine o name d)
  | .has (.str name) => some (.done (names.contains name))
  | .get (.str name) _ => some (moduleNamespaceGet r m names name)
  | .set .. => some (.done false)
  | .delete (.str name) => some (.done (!names.contains name))
  | .ownKeys => some (.done (names.map Key.str ++ c.base.ownPropertyKeys))
  | .own (.sym sym) => ordinaryBody o c (.own (.sym sym))
  | .defineOwn (.sym sym) d => ordinaryBody o c (.defineOwn (.sym sym) d)
  | .has (.sym sym) => ordinaryBody o c (.has (.sym sym))
  | .get (.sym sym) receiver => ordinaryBody o c (.get (.sym sym) receiver)
  | .delete (.sym sym) => ordinaryBody o c (.delete (.sym sym))
  | .isArray => some (.done false)
  -- Namespace [[GetPrototypeOf]] is an override. The ordinary cycle
  -- test compares identities and then stops without inspecting base storage.
  | .protoCycle target => some (.done (decide (o = target)))
  | .call .. | .construct .. => none

end Ecma262.Runtime
