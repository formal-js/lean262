module

public import Ecma262.Runtime.NativeErrors.Installation
public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.EnvironmentRecords.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.NativeErrors
open RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r caller : Realm} {h final : Heap} {k : Kind}
    {opts : ScriptSyntax.Options} {host : Host} {sort : Option Sort.Policy}

/-- The only change of type between [[Construct]] and [[Call]] is
injection of a successful object result into the language values. -/
def asValue (p : Program ObjectId) := Program.bind p fun o => Program.done (Value.object o)

private theorem capture_pure (p : Program α) (f : α → β) :
    (Program.bind p (fun a => Program.done (f a))).capture = Program.bind p.capture (fun
      | .ok o => .done (.ok (f o))
      | .error e => .done (.error e)) := by
  induction p with
  | endWith out => cases out <;> rfl
  | _ => simp only [Program.bind,Program.capture, *]

private theorem expose_asValue (r : Realm) (p : Program ObjectId) :
    exposeThrow r (asValue p) = asValue (exposeThrow r p) := by
  unfold exposeThrow
  rw [asValue,capture_pure]
  simp only [asValue,Bind.bind,Program.bind_assoc]
  congr 1
  funext out
  cases out with
  | ok => rfl
  | error err => simp only [Program.bind_assoc]; rfl

private theorem context_asValue (c : ExecutionContext) (p : Program ObjectId) :
    withContext c (asValue p) = asValue (withContext c p) := by
  unfold withContext
  rw [asValue,capture_pure]
  simp only [asValue,Bind.bind,Program.bind_assoc]
  congr 1
  funext prior
  congr 1
  funext _
  congr 1
  funext out
  cases out <;> rfl

def active (r : Realm) (k : Kind) (args : List Value) (target : ObjectId) : Program ObjectId :=
  let fn := k.intrinsic.get r
  withContext {realm := r,function := some fn}
    (exposeThrow r (errorConstructor r fn (some target) k.error args))

/-- Call and construction dispatch through the owning realm even
when the current stack and the dispatcher's fallback realm differ. -/
theorem call_dispatch (r caller : Realm) (k : Kind) (stack : ContextStack)
    (recv : Value) (args : List Value) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) :
    (ecmaDispatch caller opts host sort).body stack (k.intrinsic.get r)
        (linkedCtor r k.error) (.call recv args) =
      some (asValue (active r k args (k.intrinsic.get r))) := by
  let fn := k.intrinsic.get r
  change some (withContext {realm := r,function := some fn}
    (exposeThrow r (asValue (errorConstructor r fn (some fn) k.error args)))) = _
  rw [expose_asValue,context_asValue]
  rfl

theorem construct_dispatch (r caller : Realm) (k : Kind) (stack : ContextStack)
    (args : List Value) (target : ObjectId) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) :
    (ecmaDispatch caller opts host sort).body stack (k.intrinsic.get r)
        (linkedCtor r k.error) (.construct args target) =
      some (active r k args target) := rfl

private theorem invoked {δ : Dispatch} {o : ObjectId} {c : Cell} {m : Method α}
    {p : Program α} {out : Outcome α} (found : h.objects o = some c)
    (body : δ.body h.contexts o c m = some p) :
    Runs δ h (invoke o m) final out ↔ Runs δ h p final out := by
  rw [Conventions.method_iff]
  constructor
  · rintro ⟨cell,program,live,code,run⟩
    cases found.symm.trans live
    cases body.symm.trans code
    exact run
  · exact fun run => ⟨_,_,found,body,run⟩

theorem Installed.construct_iff (live : Installed r h k) (args : List Value)
    (target : ObjectId) {out : Outcome ObjectId} :
    Runs (ecmaDispatch caller opts host sort) h (construct (k.intrinsic.get r) args (some target)) final out ↔
    Runs (ecmaDispatch caller opts host sort) h (active r k args target) final out :=
  invoked live.ctor (construct_dispatch _ _ _ _ _ _ _ _ _)

theorem Installed.call_iff (live : Installed r h k) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host sort) h (call (.object (k.intrinsic.get r)) recv args) final out ↔
    Runs (ecmaDispatch caller opts host sort) h (asValue (active r k args (k.intrinsic.get r))) final out := by
  rw [←invoked live.ctor (call_dispatch _ _ _ _ recv args _ _ _)]
  constructor
  · intro run
    cases run with
    | step cmd next =>
      obtain ⟨_,found,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases live.ctor.symm.trans found
      exact next
  · exact fun run => .step (.read live.ctor) run

/-- Equality of all finite results, not just successful constructions.
Arguments, effects during ToString or cause lookup, and the heap after
an abrupt completion are identical. -/
theorem Installed.call_construct (live : Installed r h k) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host sort) h (call (.object (k.intrinsic.get r)) recv args) final out ↔
    Runs (ecmaDispatch caller opts host sort) h (asValue (construct (k.intrinsic.get r) args)) final out := by
  rw [live.call_iff]
  unfold asValue
  rw [Conventions.question_iff,Conventions.question_iff]
  have same (u : Heap) (res : Outcome ObjectId) :
      Runs (ecmaDispatch caller opts host sort) h (construct (k.intrinsic.get r) args) u res ↔
      Runs (ecmaDispatch caller opts host sort) h (active r k args (k.intrinsic.get r)) u res :=
    live.construct_iff args (k.intrinsic.get r)
  simp only [same]

end Ecma262.Runtime.NativeErrors
