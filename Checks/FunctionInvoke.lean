import Ecma262.Runtime.FunctionInvoke
import Ecma262.Runtime.FunctionBind.Exotic
import Ecma262.Runtime.ReflectAuditArguments

namespace Checks.FunctionInvoke
open Ecma262 Runtime Runtime.FunctionInvoke
open ReferenceRecords FunctionPrototype
open WeakConstructors (enter Entry)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {h mid final : Heap} {fn o obj target hook err : ObjectId}
  {recv v boundThis : Value} {args before : List Value} {c : Cell} {ctor : Bool}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The extra apply arguments are ignored. Neither null nor undefined
attempts to create an argument list from a primitive. Both call and
apply dispatch with zero arguments while preserving their respective
logical function identities. -/
theorem nullish (ins : Installed r h) (found : h.objects o = some c) (live : c.callable = true)
    (short : v = .undefined ∨ v = .null) :
    (Runs dispatch h (publicCall r .apply (.object o) (recv :: v :: args)) final out ↔
      Runs dispatch h (publicCall r .apply (.object o) [recv]) final out) ∧
    ∀ a b, Link r h .apply a → Link r h .call b →
    (Runs dispatch h (publicCall r .apply (.object o) (recv :: v :: args)) final out ↔
      publish r h.contexts (method dispatch o (.call recv [])) (enter h r a) final out) ∧
    (Runs dispatch h (publicCall r .call (.object o) [recv]) final out ↔
      publish r h.contexts (method dispatch o (.call recv [])) (enter h r b) final out) := by
  constructor
  · obtain ⟨a,link⟩ := ins.methods .apply
    rw [apply_short (args := recv :: v :: args) ins link found live short,
      apply_short (args := [recv]) ins link found live (.inl rfl)]
    rfl
  · intro a b left right
    exact ⟨apply_short (args := recv :: v :: args) ins left found live short,
      call_live (args := [recv]) ins right found live⟩

theorem wrong_receiver (ins : Installed r h) (fresh : h.objects err = none) :
    Runs dispatch h (publicCall r .apply .null [recv,.object obj])
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) ∧
    Runs dispatch h (publicCall r .hasInstance .null [.object obj]) h (.ok (.boolean false)) := by
  have no : ∀ id, Value.null ≠ .object id := by intro _ eq; cases eq
  exact ⟨(reject_both ins (.inl no)).2.mpr ⟨err,fresh,rfl,rfl⟩,
    (reject_instance ins (.inl no)).mpr ⟨rfl,rfl⟩⟩

/-- Calling through the installed call method keeps the bound
receiver and arguments. The logical call context remains current
while the bound exotic function forwards the call. -/
theorem bound_call (ins : Installed r h) (link : Link r h .call fn)
    (b : FunctionBind.Bound h obj target boundThis before ctor) :
    Runs dispatch h (publicCall r .call (.object obj) (recv :: args)) final out ↔
      publish r h.contexts (run dispatch (call (.object target) boundThis (before ++ args)))
        (enter h r fn) final out := by
  obtain ⟨cell,found,_,_,enabled,_⟩ := b.live
  rw [call_live ins link found enabled]
  let entered := enter h r fn
  have moved : FunctionBind.Bound entered obj target boundThis before ctor := ⟨b.live⟩
  have now : entered.objects obj = some cell := found
  have eq : ∀ f answer, method dispatch obj (.call recv args) entered f answer ↔
      run dispatch (call (.object target) boundThis (before ++ args)) entered f answer := by
    intro f answer
    rw [run,← moved.call_iff (recv := recv)]
    change _ ↔ run dispatch _ entered f answer
    rw [run_call,dispatchCall,object_at now,enabled,ite_eq_left rfl]
  change publish _ _ (method _ _ (.call recv args)) _ _ _ ↔ _
  dsimp only [entered] at eq
  cases out <;> simp only [publish,eq]

/-- The getter at 0 prevents extensions on a marker. Only then is
the revoked but callable proxy invoked. Its throw retains that mutation. -/
theorem marker (ins : Installed r h)
    (prevent : ReflectAudit.Link r h .preventExtensions fn)
    (callback : h.objects hook = some (ReflectAudit.Order.bound r fn obj))
    (openMarker : h.objects obj = some ReflectAudit.blank)
    (items : h.objects o = some (ReflectAudit.Order.list hook))
    (targetCell : h.objects target = some ReflectAudit.revoked)
    (fresh : h.objects err = none) :
    let after := h.set obj ReflectAudit.closed
    Runs (ecmaDispatch r) h (publicCall r .apply (.object target) [recv,.object o])
      (after.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  intro after
  obtain ⟨f,link⟩ := ins.methods .apply
  let caller := enter h r f
  have pre : ReflectAudit.Link r caller .preventExtensions fn :=
    ⟨prevent.1,⟨prevent.2.live⟩⟩
  have input := ReflectAudit.Order.list_effect pre callback openMarker items
  have neq : target ≠ obj := by
    intro eq
    rw [eq,openMarker] at targetCell
    have diff := congrArg Cell.callable (Option.some.inj targetCell)
    contradiction
  have space : after.objects err = none := (Heap.get_other _ _ _ _
    (show err ≠ obj by intro eq; rw [eq,openMarker] at fresh; contradiction)).trans fresh
  have current : after.objects target = some ReflectAudit.revoked :=
    (Heap.get_other _ _ _ _ neq).trans targetCell
  rw [apply_error ins link targetCell rfl]
  refine ⟨enter after r f,_,.fault .typeError,.inr ⟨caller.set obj ReflectAudit.closed,[.boolean true],?_,?_⟩,
    ⟨err,space,rfl,rfl⟩,rfl⟩
  · change arguments _ _ (.object o) _ _ _
    rw [← run_list]
    exact input
  · have seen : (enter after r f).objects target = some ReflectAudit.revoked := current
    change dispatchCall _ _ recv _ (enter after r f) _ _
    rw [dispatchCall,object_at seen]
    exact ⟨_,.raise .typeError,current,rfl,.done⟩

def customCell (r : Realm) (hook : ObjectId) : Cell :=
  {RealmCase.blank hook with
    base := (Ordinary.create none).put (.sym r.hasInstanceSymbol) ⟨.data (.object hook) true,true,true⟩}

/-- The primitive instance must not cause an early return before the
bound-function test. The target's own handler returns true. -/
theorem bound_primitive (ins : Installed r h)
    (b : FunctionBind.Bound h obj target boundThis before ctor)
    (marked : h.objects target = some (customCell r hook))
    (boolean : Entry r h hook .booleanCtor (lit "Boolean") 1 true) :
    Runs dispatch h (publicCall r .hasInstance (.object obj) [.boolean true]) h
      (.ok (.boolean true)) := by
  obtain ⟨fn,link⟩ := ins.methods .hasInstance
  let caller := enter h r fn
  obtain ⟨cell,live,flavor,_,enabled,_⟩ := b.live
  rw [test_ok ins link]
  refine ⟨caller,true,?_,rfl,rfl⟩
  have found : caller.objects obj = some cell := live
  rw [test_bound found enabled flavor,custom_ok]
  refine .inr ⟨caller,hook,.boolean true,?_,?_,rfl⟩
  · obtain ⟨f,atHook,_,_,ok,_⟩ := boolean.live
    have located : caller.objects target = some (customCell r hook) := marked
    have prop : (customCell r hook).base.own (.sym r.hasInstanceSymbol) =
        some ⟨.data (.object hook) true,true,true⟩ := by simp [customCell,Ordinary.put]
    have got := ProxyAudit.exact_data (initial := initial) (opts := opts) (host := host)
      (policy := policy) located ⟨rfl,fun _ => rfl⟩ prop (.object target)
    refine .inl ⟨caller,.object hook,?_,?_⟩
    · rw [RegExpReplaceAudit.readKey,←run_invoke]; exact got.run
    · have current : caller.objects hook = some f := atHook
      rw [ComparisonAudit.handler,object_at current,ok,ite_eq_left rfl]
      exact ⟨rfl,rfl⟩
  · have entry : Entry r caller hook .booleanCtor (lit "Boolean") 1 true := ⟨boolean.live⟩
    rw [←run_call,run,entry.call_iff]
    apply withContext_restores _ _ (enter caller r hook) _ _ _
    apply Runs.expose_normal
    exact .done

/-- The public call's selected realm matters for an exotic function
that makes an arguments array before calling the trap. -/
theorem builtin_realm {u a : ObjectId} {rr : Realm}
    (ins : Installed r h) (entry : Entry rr h hook (.reflect .set) (lit "set") 3 false)
    (found : h.objects target = some (RealmCase.blank hook))
    (handler : h.objects u = some (RealmCase.hooks hook))
    (active : ProxyAudit.Active h o target u)
    (enabled : h.objects o = some c) (ok : c.callable = true) (fresh : h.objects a = none)
    (different : (ProxyAudit.current h initial).arrayProto ≠ r.arrayProto) :
    ∃ f cell arr, Runs dispatch h (publicCall r .call (.object o) [.string (lit "x")]) f
        (.ok (.boolean true)) ∧
      Runs dispatch h (publicCall r .apply (.object o) [.string (lit "x")]) f
        (.ok (.boolean true)) ∧ f.objects target = some cell ∧
      cell.base.own (key "x") = some ⟨.data (.object a) true,true,true⟩ ∧
      f.objects a = some arr ∧ arr.flavor = .array ∧ arr.base.prototype = some r.arrayProto ∧
      arr.base.prototype ≠ some (ProxyAudit.current h initial).arrayProto := by
  obtain ⟨f,cell,arr,go,applied,atTarget,prop,atArray,kind,proto⟩ :=
    RealmCase.observed_prototype (initial := initial) (opts := opts) (host := host)
      (policy := policy) ins entry found handler active enabled ok fresh (key "x")
  exact ⟨f,cell,arr,go,applied,atTarget,prop,atArray,kind,proto,fun eq => different
    (Option.some.inj (eq.symm.trans proto))⟩

end Checks.FunctionInvoke
