module

public import Ecma262.Runtime.Conformance
public import Ecma262.Runtime.RealmAudit.Index.Steps

@[expose] public section

namespace Ecma262.Runtime.Installation
open Conformance

/-- Test the object and property separately so an absent object does
not pass a test requiring an absent own property. -/
def attr (h : Heap) (o : ObjectId) (name : JSString) (p : Option Property) : Bool :=
  (h.objects o).any fun c => decide (c.base.own (.str name) = p)

def methodCode (m : ObjectProtoMethod) : Nat :=
  match m with
  | .hasOwnProperty => 0
  | .isPrototypeOf => 1
  | .propertyIsEnumerable => 2
  | .toLocaleString => 3
  | .toString => 4
  | .valueOf => 5
  | .getProto => 6
  | .setProto => 7
  | .defineGetter => 8
  | .defineSetter => 9
  | .lookupGetter => 10
  | .lookupSetter => 11

def function (r : Realm) (h : Heap) (o : ObjectId) (op : ObjectProtoMethod)
    (name : JSString) (arity : Nat) : Bool :=
  (h.objects o).any fun c =>
    match c.flavor with
    | .builtin (.objectProto m) =>
      decide (methodCode m = methodCode op ∧ c.callable = true ∧ c.base.prototype = some r.functionProto ∧
        c.base.own (key "name") = some ⟨.data (.string name) false,false,true⟩ ∧
        c.base.own lengthKey = some ⟨.data (.number (Number.ofInt arity)) false,false,true⟩)
    | _ => false

def pair (r : Realm) (h : Heap) : Bool :=
  if r.browser then
    match (h.objects r.objectProto).bind (fun c => c.base.own (key "__proto__")) with
    | some ⟨.accessor (some g) (some s),false,true⟩ =>
      function r h g .getProto (lit "get __proto__") 0 &&
      function r h s .setProto (lit "set __proto__") 1
    | _ => false
  else attr h r.objectProto (lit "__proto__") none

def legacy (r : Realm) (h : Heap) (name : JSString) (arity : Nat) (op : ObjectProtoMethod) : Bool :=
  if r.browser then
    match (h.objects r.objectProto).bind (fun c => c.base.own (.str name)) with
    | some ⟨.data (.object f) true,false,true⟩ => function r h f op name arity
    | _ => false
  else attr h r.objectProto name none

/-- Default concurrent host, with WeakRef.prototype.constructor enabled.
Neither host feature depends on the browser mode. -/
def test (r : Realm) (h : Heap) : Bool :=
  attr h r.globalObject (lit "SharedArrayBuffer")
    (some ⟨.data (.object r.sharedArrayBufferConstructor) true,false,true⟩) &&
  pair r h &&
  legacyMethods.all (fun (name,n,op) => legacy r h name n op) &&
  attr h (r.weakProto .ref) (lit "constructor")
    (some ⟨.data (.object (r.weakConstructor .ref)) true,false,true⟩)

end Ecma262.Runtime.Installation
