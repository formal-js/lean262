module

public import Ecma262.Runtime.ReflectAuditInvocation

@[expose] public section

namespace Ecma262.Runtime.ReflectAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
open StandardObjects
open WeakConstructors (Entry enter wrap)
variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {o p fn err : ObjectId} {c : Cell} {op : ReflectMethod} {args : List Value}
  {target value recv name : Value} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
open ReferenceRecords

def typeError (r : Realm) (h : Heap) (err : ObjectId) :=
  h.set err (errorCell (r.errorProto (.native .typeError)))

theorem Installed.nonobject (installed : Installed r h) (free : h.objects err = none)
    (op : ReflectMethod) (primitive : target.kind ≠ .object) (rest : List Value) :
    Public (ecmaDispatch initial opts host policy) r h op (target :: rest)
      (typeError r h err) (.error (.thrown (.object err))) := by
  apply installed.fault free
  intro fn
  change run _ _ _ _ _
  rw [exact_steps]
  cases target <;> first | exact ⟨rfl,rfl⟩ | exact (primitive rfl).elim

theorem Installed.omitted (installed : Installed r h) (free : h.objects err = none)
    (op : ReflectMethod) :
    Public (ecmaDispatch initial opts host policy) r h op []
      (typeError r h err) (.error (.thrown (.object err))) := by
  apply installed.fault free
  intro fn
  change run _ _ _ _ _
  rw [exact_steps]
  exact ⟨rfl,rfl⟩

theorem Installed.explicit_undefined (installed : Installed r h)
    (live : h.objects o = some c) (ctor : c.constructor = true)
    (free : h.objects err = none) (arg : Value) :
    Public (ecmaDispatch r) r h .construct [.object o,arg,.undefined]
      (typeError r h err) (.error (.thrown (.object err))) := by
  apply installed.fault free
  intro fn
  refine .step (.read live) ?_
  simp only [Program.bind,ctor]
  exact .done

theorem Installed.bad_proto (installed : Installed r h) (free : h.objects err = none)
    (o : ObjectId) (proto : Value) (nonobject : proto.kind ≠ .object) (nonnull : proto ≠ .null) :
    Public (ecmaDispatch r) r h .setPrototypeOf [.object o,proto]
      (typeError r h err) (.error (.thrown (.object err))) := by
  apply installed.fault free
  intro fn
  cases proto <;> first | exact .done | exact (nonobject rfl).elim | exact (nonnull rfl).elim

/-- This proxy originally wrapped a constructor. Revocation clears the
target and handler while retaining the call and construct methods. -/
def revoked : Cell :=
  {base := Ordinary.create none,flavor := .proxy none,callable := true,constructor := true}

def revokedArgs (target list attrs : ObjectId) : ReflectMethod → List Value
  | .apply => [.object target,.undefined,.object list]
  | .construct => [.object target,.object list]
  | .defineProperty => [.object target,.string (lit "x"),.object attrs]
  | .set => [.object target,.string (lit "x"),.boolean true]
  | .setPrototypeOf => [.object target,.null]
  | _ => [.object target,.string (lit "x")]

variable {a : ObjectId}

def stopped (h : Heap) : ReflectMethod → Heap
  | .apply => {h with contexts := releaseTop h.contexts}
  | _ => h

theorem revoked_steps (found : h.objects o = some revoked)
    (list : h.objects p = some (StandardConstructors.Generic.inserted value))
    (attrs : h.objects a = some blank) (op : ReflectMethod) :
    Runs (ecmaDispatch r) h (reflectMethod r op (revokedArgs o p a op)) (stopped h op)
      (.error (.fault .typeError)) := by
  cases op with
  | apply =>
    refine .step (.read found) ?_
    change Runs _ _ (Program.bind (createListFromArrayLike r (.object p) Program.done) _) _ _
    apply Runs.bind_normal (singleton list r)
    refine .step .contexts (.step .replaceContexts ?_)
    exact .step (.read found) (.step (.invoke found (body := .raise .typeError) rfl .done) .done)
  | construct =>
    refine .step (.read found) ?_
    change Runs _ _ (Program.bind (createListFromArrayLike r (.object p) Program.done) _) _ _
    apply Runs.bind_normal (singleton list r)
    exact .step (.invoke found (body := .raise .typeError) rfl .done) .done
  | defineProperty =>
    change Runs _ _ (Program.bind (toPropertyDescriptor r (.object a)) _) _ _
    apply Runs.bind_normal (empty_descriptor attrs r)
    exact .step (.invoke found (body := .raise .typeError) rfl .done) .done
  | _ => exact .step (.invoke found (body := .raise .typeError) rfl .done) .done

theorem Installed.revoked (installed : Installed r h)
    (found : h.objects o = some ReflectAudit.revoked)
    (list : h.objects p = some (StandardConstructors.Generic.inserted value))
    (attrs : h.objects a = some blank) (free : h.objects err = none) (op : ReflectMethod) :
    Public (ecmaDispatch r) r h op (revokedArgs o p a op)
      (typeError r h err) (.error (.thrown (.object err))) := by
  obtain ⟨fn,lookup,link⟩ := installed.lookup (initial := r) (opts := {}) (host := {}) (policy := none) op
  let inside := enter h r fn
  have go := revoked_steps (h := inside) (r := r) found list attrs op
  have space : (stopped inside op).objects err = none := by cases op <;> exact free
  refine ⟨fn,lookup,link.observed_iff.mpr
    ⟨stopped inside op,typeError r (stopped inside op) err,.fault .typeError,?_,⟨err,space,rfl,rfl⟩,?_⟩⟩
  · rw [← exact_steps]; exact go
  · cases op <;> rfl

end Ecma262.Runtime.ReflectAudit
