module

public import Ecma262.Runtime.Uint8Audit.Methods

@[expose] public section

namespace Ecma262.Runtime.Uint8Audit
open Memory Uint8 StandardObjects
open WeakConstructors (enter wrap Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h mid final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {op : Uint8Method} {fn o err : ObjectId}
  {args : List Value} {recv : Value} {out : Outcome Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

def Linked (r : Realm) (h : Heap) (op : Uint8Method) (fn : ObjectId) :=
  Entry r h fn (.uint8 op) op.name op.arity false

theorem Installed.lookup (installed : Installed r h)
    (typed : TypedConstructors.Record r h .u8) (op : Uint8Method) :
    ∃ fn, Runs dispatch h (get (target r .u8 (static op)) (.str op.name)) h (.ok (.object fn)) ∧
      Linked r h op fn := by
  obtain ⟨fn,desc,entry⟩ := (installed.present op).linked
  refine ⟨fn,?_,entry⟩
  unfold property target at desc
  unfold target
  split <;> rename_i which <;> simp only [which,Bool.false_eq_true,↓reduceIte] at desc
  · obtain ⟨c,found,_,tag,_⟩ := typed.constructor
    simp only [own,found,Option.bind_some] at desc
    exact (TypedConstructors.data_get found tag desc).mpr ⟨rfl,rfl⟩
  · obtain ⟨c,found,flavor,plain,_⟩ := typed.ordinary
    simp only [own,found,Option.bind_some] at desc
    refine .step (.invoke found (body := ordinaryGet (r.typedProto .u8) (.str op.name)
      (.object (r.typedProto .u8))) ?_ ?_) .done
    · simp [ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,ordinaryBody]
    · refine .step (.invoke found (body := .done (some (Attributes.data {} (.object fn))))
        ?_ .done) .done
      simp [ecmaDispatch,runtimeDispatch,flavor,plain,objectDispatch,ordinaryBody,desc]

theorem Linked.call_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    Runs dispatch h (wrap r fn (uint8Method r op recv args)) final out :=
  WeakConstructors.Entry.call_iff link

theorem Linked.succeeds (link : Linked r h op fn)
    (run : Runs dispatch (enter h r fn) (uint8Method r op recv args) final (.ok v)) :
    Runs dispatch h (call (.object fn) recv args) {final with contexts := h.contexts} (.ok v) :=
  link.call_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_normal r))

theorem Linked.throws (link : Linked r h op fn)
    (run : Runs dispatch (enter h r fn) (uint8Method r op recv args) final (.error (.thrown v))) :
    Runs dispatch h (call (.object fn) recv args)
      {final with contexts := h.contexts} (.error (.thrown v)) :=
  link.call_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_thrown r))

theorem Linked.typeError (link : Linked r h op fn)
    (run : Runs dispatch (enter h r fn) (uint8Method r op recv args) final (.error (.fault .typeError)))
    (fresh : final.objects err = none) :
    Runs dispatch h (call (.object fn) recv args)
      {(final.set err (errorCell (r.errorProto (.native .typeError)))) with contexts := h.contexts}
      (.error (.thrown (.object err))) :=
  link.call_iff.mpr (withContext_restores _ _ _ _ _ _ (run.expose_fault r fresh))

theorem Linked.rejects_untyped (link : Linked r h op fn) (instanceMethod : static op = false)
    {c : Cell} (found : h.objects o = some c) (missing : c.typedArray = none)
    (args : List Value) (fresh : h.objects err = none) :
    Runs dispatch h (call (.object fn) (.object o) args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply link.typeError (final := enter h r fn) _ fresh
  have failed := untyped (δ := dispatch) (h := enter h r fn) (o := o) found missing
  cases op <;> first | contradiction | exact Runs.bind_abrupt failed

theorem Linked.fromHex_error (link : Linked r h .fromHex fn) (recv : Value)
    {s : JSString} (invalid : (fromHex s).syntaxError = true) (fresh : h.objects err = none) :
    Runs dispatch h (call (.object fn) recv [.string s])
      (h.set err (syntaxCell r)) (.error (.thrown (.object err))) := by
  apply link.throws (final := (enter h r fn).set err (syntaxCell r))
  exact reject invalid (h := enter h r fn) fresh

end Ecma262.Runtime.Uint8Audit
