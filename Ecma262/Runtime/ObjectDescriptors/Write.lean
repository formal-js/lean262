module

public import Ecma262.Runtime.ObjectDescriptors.Read

@[expose] public section

namespace Ecma262.Runtime.ObjectDescriptors
open ReferenceRecords
open ArgumentAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {o p : ObjectId}

def fresh (proto : Option ObjectId) : Effect ObjectId :=
  allocate {base := Ordinary.create proto}

theorem run_fresh (proto : Option ObjectId) :
    run δ (ordinaryObjectCreate proto) = fresh proto := run_alloc _

def put (δ : Dispatch) (o : ObjectId) (k : Key) (v : Value) : Effect Unit :=
  GlobalAudit.define δ o k (dataDescriptor v)

theorem run_put (o : ObjectId) (k : Key) (v : Value) :
    run δ (createDataPropertyOrThrow o k v) = put δ o k v :=
  GlobalAudit.run_define _ _ _

def entries (d : Descriptor) : List (Key × Value) :=
  let first := match d.fields with
    | .data v w => [(key "value",v),(key "writable",w.map Value.boolean)]
    | .accessor g s => [(key "get",g.map accessorValue),(key "set",s.map accessorValue)]
  let flags := [(key "enumerable",d.enumerable.map Value.boolean),
                (key "configurable",d.configurable.map Value.boolean)]
  (first ++ flags).filterMap fun (k,x) => x.map (k,·)

def publish (δ : Dispatch) (o : ObjectId) : List (Key × Value) → Effect Value
  | [] => success (.object o)
  | (k,v) :: xs => followed (put δ o k v) fun _ => publish δ o xs

/-- FromPropertyDescriptor. The field list records the observable creation
order, retaining an explicit undefined getter or setter. -/
def expose (δ : Dispatch) (r : Realm) : Option Descriptor → Effect Value
  | none => success .undefined
  | some d => followed (fresh (some r.objectProto)) fun o => publish δ o (entries d)

theorem run_expose (desc : Option Descriptor) :
    run δ (fromPropertyDescriptor r desc) = expose δ r desc := by
  rcases desc with _|⟨f,e,c⟩
  · exact run_done _
  cases f with
  | data a b | accessor a b =>
    cases a <;> cases b <;> cases e <;> cases c <;>
      simp only [fromPropertyDescriptor, Bind.bind, pure, run_bind,
        run_fresh,run_put,run_done,expose,entries,List.cons_append,
        List.nil_append,List.filterMap_cons,List.filterMap_nil,Option.map, publish]

def ownDescription (δ : Dispatch) (r : Realm) (o : ObjectId) (k : Key) : Effect Value :=
  followed (method δ o (.own k)) fun p => expose δ r (p.map fullDescriptor)

theorem run_description (o : ObjectId) (k : Key) :
    run δ (descriptorObject r o k) = ownDescription δ r o k := by
  simp only [descriptorObject,ownDescription,Bind.bind,run_bind,run_invoke,run_expose]

end Ecma262.Runtime.ObjectDescriptors
