module

public import Ecma262.Runtime.ErrorFamilies.Creation

@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open ReferenceRecords
open RegExpInstances (OrdinaryMethods)
open RealmStages (data)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {δ : Dispatch} {r owner caller : Realm} {h mid f : Heap} {fn o target p : ObjectId}
    {k : ErrorKind} {args : List Value} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy}

/-- The typed presence bit represents the singleton slot domain
{undefined}. No user-visible property is added by initialization. -/
def slotValue (c : Cell) : Option Value :=
  if c.hasErrorData then some .undefined else none

theorem initial (p o : ObjectId) (δ : Dispatch) (h : Heap) :
    let c := errorCell p
    let generic := ordinaryWithSlots (some p) ["ErrorData"]
    let after := h.set o c
    {generic.initializeSlots ["ErrorData"] with errorData := true} = c ∧
    Instances.FreshOrdinary c p ∧ slotValue c = some .undefined ∧
    ObjectProto.builtinTag c false = lit "Error" ∧
    Runs δ after (isError (.object o)) after (.ok true) := by
  obtain ⟨shape,_,tag,test⟩ := Instances.error_instance p o δ h
  exact ⟨rfl,shape,rfl,tag,test⟩

theorem instance_methods (ordinary : OrdinaryMethods δ) (base : Ordinary)
    (p o : ObjectId) (stack : ContextStack) (m : Method α) :
    let c := {errorCell p with base}
    slotValue c = some .undefined ∧ ObjectProto.builtinTag c false = lit "Error" ∧
    δ.body stack o c m = ordinaryBody o c m :=
  ⟨rfl,rfl,ordinary _ _ _ _ rfl rfl⟩

theorem Properties.selected (props : Properties r h k) :
    let fn := r.errorConstructor k
    let inside := entered r fn h
    select (ecmaDispatch caller opts host policy) r k fn inside inside (.ok (r.errorProto k)) := by
  intro fn inside
  obtain ⟨c,found,code,_⟩ := props.function
  have link := props.link
  simp only [StandardObjects.own,found,Option.bind_some] at link
  exact override _ _ (CollectionInstances.builtin_get (owner := r) (fn := fn) found code link)

theorem Properties.make (props : Properties r h k) (fresh : h.objects o = none)
    (fields : initialization (ecmaDispatch caller opts host policy) r k args o
      ((entered r (r.errorConstructor k) h).set o (errorCell (r.errorProto k))) f (.ok ())) :
    Runs (ecmaDispatch caller opts host policy) h (construct (r.errorConstructor k) args)
      {f with contexts := h.contexts} (.ok o) :=
  props.code.construct (target := r.errorConstructor k)
    (created.mpr ⟨_,_,props.selected,fresh,fields⟩)

/-- Successful super construction with a derived prototype. Prototype
selection precedes freshness even if the lookup allocates or throws. -/
theorem Code.derived (code : Code r h fn k)
    (lookup : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (Runtime.get target (key "prototype")) mid (.ok (.object p)))
    (fresh : mid.objects o = none)
    (fields : initialization (ecmaDispatch caller opts host policy) r k args o
      (mid.set o (errorCell p)) f (.ok ())) :
    Runs (ecmaDispatch caller opts host policy) h (Runtime.construct fn args (some target))
      {f with contexts := h.contexts} (.ok o) :=
  code.construct (created.mpr ⟨_,_,override _ _ lookup,fresh,fields⟩)

/-- The intrinsic fallback comes from NewTarget's realm. It may differ
from both the constructor realm and the dispatcher's fallback realm. -/
theorem Code.foreign (code : Code r h fn k) {value : Value} {cell : Cell}
    (lookup : Runs (ecmaDispatch caller opts host policy) (entered r fn h)
      (Runtime.get target (key "prototype")) mid (.ok value))
    (primitive : ∀ p, value ≠ .object p)
    (live : mid.objects target = some cell) (home : cell.realm = some owner)
    (fresh : mid.objects o = none)
    (fields : initialization (ecmaDispatch caller opts host policy) r k args o
      (mid.set o (errorCell (owner.errorProto k))) f (.ok ())) :
    Runs (ecmaDispatch caller opts host policy) h (Runtime.construct fn args (some target))
      {f with contexts := h.contexts} (.ok o) :=
  code.construct (created.mpr ⟨_,_,fallback _ lookup primitive
    (CollectionInstances.realm_of _ _ live home),fresh,fields⟩)

theorem no_fields (simple : k ≠ .aggregate ∧ k ≠ .suppressed) :
    initialization δ r k [] o = success () := by
  cases k
  case aggregate => exact (simple.1 rfl).elim
  case suppressed => exact (simple.2 rfl).elim
  all_goals exact followed_success _ _

theorem Properties.empty_new (props : Properties r h k) (fresh : h.objects o = none)
    (simple : k ≠ .aggregate ∧ k ≠ .suppressed) :
    Runs (ecmaDispatch caller opts host policy) h (construct (r.errorConstructor k))
      (h.set o (errorCell (r.errorProto k))) (.ok o) := by
  have noInit := no_fields (δ := ecmaDispatch caller opts host policy) (r := r)
    (o := o) simple
  exact props.make (f := (entered r (r.errorConstructor k) h).set o (errorCell (r.errorProto k)))
    (args := []) fresh (by rw [noInit]; exact ⟨rfl,rfl⟩)

theorem add {c : Cell} {name : Key} (ordinary : OrdinaryMethods δ)
    (found : h.objects o = some c) (flavor : c.flavor = .ordinary) (plain : c.typedArray = none)
    (ext : c.base.extensible = true) (empty : c.base.own name = none) (v : Value) :
    put δ o name v h (h.set o (data c name v)) (.ok ()) := by
  rw [←run_put]
  refine .step (.invoke found (body := saveChange o c (true,(data c name v).base))
    ?_ (.step (.write found) .done)) .done
  rw [ordinary _ _ _ _ flavor plain]
  simp only [ordinaryBody,Ordinary.defineOwnProperty,empty,Descriptor.validate,ext]
  rfl

def suppressedCell (p : ObjectId) (first second : Value) : Cell :=
  data (data (errorCell p) (key "error") first) (key "suppressed") second

def suppressedHeap (h : Heap) (o p : ObjectId) (first second : Value) :=
  (h.set o (data (errorCell p) (key "error") first)).set o (suppressedCell p first second)

/-- Even omitted error arguments become own properties with undefined
values. No cause lookup occurs, and an extra options argument is ignored. -/
theorem suppressed (ordinary : OrdinaryMethods δ) (live : h.objects o = some (errorCell p))
    (noMessage : argument args 2 = .undefined) :
    let x := argument args 0
    let y := argument args 1
    let c := suppressedCell p x y
    let after := suppressedHeap h o p x y
    initialization δ r .suppressed args o h after (.ok ()) ∧
    after.objects o = some c ∧ c.base.prototype = some p ∧ slotValue c = some .undefined ∧
    c.base.order = [key "error",key "suppressed"] ∧
    c.base.own (key "error") = some (StandardObjects.Attributes.data {} x) ∧
    c.base.own (key "suppressed") = some (StandardObjects.Attributes.data {} y) ∧
    c.base.own (key "message") = none ∧ c.base.own (key "cause") = none := by
  intro x y c after
  refine ⟨?_,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [initialization,messageIndex,noMessage,message,ne_eq,not_true_eq_false,
    ite_false,followed_success,fields]
  have one := add (name := key "error") ordinary live rfl rfl rfl rfl x
  exact .inl ⟨_,_,one,add ordinary (Heap.get_set ..) rfl rfl rfl rfl y⟩

/-- AggregateError with an exhausted iterator. The actual iterator
operations can change the heap. An empty array is freshly allocated
after exhaustion, and "errors" points at that specific object. -/
theorem aggregate_empty (ordinary : OrdinaryMethods δ) {it : IteratorRecord}
    {source : Value} {array : ObjectId}
    (iter : ArgumentAudit.sync δ r source h mid (.ok it))
    (done : ArgumentAudit.stepValue δ r it mid f (.ok none))
    (still : f.objects o = some (errorCell p)) (fresh : f.objects array = none) :
    let a : Cell := {base := arrayBase (some r.arrayProto) 0,flavor := .array}
    let c := data (errorCell p) (key "errors") (.object array)
    let after := (f.set array a).set o c
    initialization δ r .aggregate [source] o h after (.ok ()) ∧
    after.objects o = some c ∧ after.objects array = some a ∧
    c.base.own (key "errors") = some (StandardObjects.Attributes.data {} (.object array)) ∧
    c.base.prototype = some p ∧ slotValue c = some .undefined := by
  intro a c after
  have ne : array ≠ o := by intro eq; rw [eq,still] at fresh; contradiction
  have preserve := (Heap.get_other f array o a (Ne.symm ne)).trans still
  refine ⟨?_,Heap.get_set ..,(Heap.get_other _ _ _ _ ne).trans (Heap.get_set ..),rfl,rfl,rfl⟩
  have allocated : run δ (createArrayFromList r []) f (f.set array a) (.ok array) :=
    .step (.alloc fresh) .done
  change (followed (success ()) fun _ =>
    followed (success ()) fun _ => errors δ r o source) h after (.ok ())
  rw [followed_success,followed_success,errors]
  exact .inl ⟨_,_,iter,.inl ⟨_,_,.done done,
    .inl ⟨_,_,allocated,add ordinary preserve rfl rfl rfl rfl (.object array)⟩⟩⟩

end Ecma262.Runtime.ErrorFamilies
