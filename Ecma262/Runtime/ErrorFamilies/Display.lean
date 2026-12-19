module

public import Ecma262.Runtime.ErrorFamilies.Instances
public import Ecma262.Runtime.TemplateAudit.Untagged

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ErrorFamilies
open ReferenceRecords OperatorsAudit
open RegExpInstances (OrdinaryMethods)
open StringInstances (invoke_iff)
open TemplateAudit (concatenate joined)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {δ : Dispatch} {r : Realm} {h : Heap} {k : ErrorKind} {v : Value}
    {p o : ObjectId} {c : Cell}

theorem run_isError : run δ (isError v) = slot Cell.hasErrorData v := by
  cases v <;> first | exact run_done _ | skip
  simp only [isError,slot,Bind.bind,pure,run_bind,run_read,run_done]

def property (δ : Dispatch) (r : Realm) (o : ObjectId) (key : Key) (default : JSString) :=
  followed (method δ o (.get key (.object o))) fun v =>
    if v = .undefined then success default else coercion δ (toJSString r.options v)

def display (δ : Dispatch) (r : Realm) (v : Value) : Effect Value :=
  followed (ArgumentAudit.expectObject v) fun o =>
  followed (property δ r o (key "name") (lit "Error")) fun name =>
  followed (property δ r o (key "message") JSString.empty) fun message =>
  if name.val = [] then success (.string message)
  else if message.val = [] then success (.string name)
  else followed (concatenate (name.val ++ [58,32] ++ message.val)) fun text =>
    success (.string text)

/-- Both Get and ToString of name precede even the Get of message.
An empty converted name does not suppress reading the message. -/
theorem run_string : run δ (errorString r v) = display δ r v := by
  simp only [errorString,display,property,Runtime.get,Bind.bind,pure,run_bind,
    ArgumentAudit.run_object_required,run_invoke,run_done,run_if,run_coercion,
    joined,List.isEmpty_iff,ArgumentAudit.followed_assoc]
  repeat' first | rfl | (apply congrArg (followed _); funext x) | split

private theorem data_read (ordinary : OrdinaryMethods δ) (live : h.objects o = some c)
    (flavor : c.flavor = .ordinary) (plain : c.typedArray = none) {name : Key}
    (prop : c.base.own name = some (StandardObjects.Attributes.data {} v)) (recv : Value) :
    Runs δ h (invoke o (.get name recv)) h (.ok v) := by
  have read : Runs δ h (invoke o (.own name)) h (.ok (some (StandardObjects.Attributes.data {} v))) := by
    rw [invoke_iff (p := .done (c.base.own name)) live (ordinary _ _ _ _ flavor plain),prop]
    exact .done
  rw [invoke_iff (p := ordinaryGet o _ _) live (ordinary _ _ _ _ flavor plain)]
  exact Runs.bind_normal read .done

/-- Ordinary inheritance, with the instance as Receiver even on the
second lookup. No constructor property is consulted. -/
theorem inherited (ordinary : OrdinaryMethods δ) {name : Key}
    (live : h.objects o = some (errorCell p))
    (read : Runs δ h (invoke p (.get name (.object o))) h (.ok v)) :
    Runs δ h (Runtime.get o name) h (.ok v) := by
  have methods {α} (m : Method α) := ordinary h.contexts o (errorCell p) m rfl rfl
  unfold Runtime.get
  rw [invoke_iff (p := ordinaryGet o _ _) live (methods (.get _ _))]
  have missing : Runs δ h (invoke o (.own name)) h (.ok none) :=
    .step (.invoke live (methods (.own _)) .done) .done
  have parent : Runs δ h (invoke o .getProto) h (.ok (some p)) :=
    .step (.invoke live (methods .getProto) .done) .done
  exact Runs.bind_normal missing (Runs.bind_normal parent read)

theorem Properties.default_values (props : Properties r h k) (ordinary : OrdinaryMethods δ)
    (recv : Value) :
    let p := r.errorProto k
    Runs δ h (invoke p (.get (key "name") recv)) h (.ok (.string k.name)) ∧
    Runs δ h (invoke p (.get (key "message") recv)) h (.ok (.string JSString.empty)) ∧
    Runs δ h (invoke p (.get (key "constructor") recv)) h (.ok (.object (r.errorConstructor k))) := by
  obtain ⟨_,live,flavor,plain,_⟩ := props.ordinary
  have name := props.label
  have message := props.empty
  have ctor := props.back
  simp only [StandardObjects.own,live,Option.bind_some] at name message ctor
  exact ⟨data_read ordinary live flavor plain name recv,
    data_read ordinary live flavor plain message recv,data_read ordinary live flavor plain ctor recv⟩

theorem empty_string {name : JSString}
    (nameRead : Runs δ h (Runtime.get o (key "name")) h (.ok (.string name)))
    (messageRead : Runs δ h (Runtime.get o (key "message")) h (.ok (.string JSString.empty))) :
    Runs δ h (errorString r (.object o)) h (.ok (.string name)) := by
  change run δ _ _ _ _
  rw [run_string,display,ArgumentAudit.expectObject,followed_success]
  have get {k : Key} {value : JSString} (fallback : JSString)
      (ok : Runs δ h (Runtime.get o k) h (.ok (.string value))) :
      property δ r o k fallback h h (.ok value) := by
    change run δ _ _ _ _ at ok
    rw [Runtime.get,run_invoke] at ok
    exact .inl ⟨_,_,ok,rfl,rfl⟩
  refine .inl ⟨_,_,get _ nameRead,.inl ⟨_,_,get _ messageRead,?_⟩⟩
  dsimp only
  split
  · rename_i eq
    have zero : name = JSString.empty := Subtype.ext eq
    exact ⟨rfl,by rw [zero]⟩
  · rw [ite_eq_left (show JSString.empty.val = [] from rfl)]
    exact ⟨rfl,rfl⟩

theorem Properties.prototype_string (props : Properties r h k) (ordinary : OrdinaryMethods δ) :
    Runs δ h (errorString r (.object (r.errorProto k))) h (.ok (.string k.name)) := by
  obtain ⟨name,msg,_⟩ := props.default_values ordinary (.object (r.errorProto k))
  exact empty_string name msg

theorem Properties.instance_string (props : Properties r h k) (ordinary : OrdinaryMethods δ)
    (live : h.objects o = some (errorCell (r.errorProto k))) :
    Runs δ h (errorString r (.object o)) h (.ok (.string k.name)) := by
  obtain ⟨name,msg,_⟩ := props.default_values ordinary (.object o)
  exact empty_string (inherited ordinary live name) (inherited ordinary live msg)

end Ecma262.Runtime.ErrorFamilies
