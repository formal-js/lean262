import Ecma262.Runtime.ClassEarlyAudit.Initializers

namespace Checks.ClassInitializers
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ClassEarlyAudit.Initializers

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Whatever its operand, a direct Yield/Await initializer cannot make the
field evaluator return normally without interruption. -/
theorem direct (r : Realm) (fn : ObjectId) (s : FunctionSlots)
    (field : s.fieldInitializerName = some name) (ordinary : s.classConstructor = false)
    (receiver : ObjectId) (e : IR.Code) :
    let call := fun c : IR.Code => ordinaryCall r fn s
      (ClassAudit.fieldCode r [] name {code := c}) (.object receiver) []
    Blocked (call .yieldEmpty) ∧ Blocked (call (.yield e false)) ∧ Blocked (call (.await e)) := by
  intro call
  exact ⟨fieldCall field ordinary rfl rfl (blocked_yield r none) _ _,
    fieldCall field ordinary rfl rfl (blocked_yield r (some (e.denote r))) _ _,
    fieldCall field ordinary rfl rfl (blocked_await r (e.denote r)) _ _⟩

private def source (s : String) : SourceText :=
  .points (s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩)

/- None of these programs calls a host math, power or date formatter.
This isolated fixture is used only by the executable regressions below.
The certificates and absence-of-normal-return theorems are parametric. -/

private def policies : RealmLayout.Policies where
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date := fun _ _ => JSString.empty}
  mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => Ecma262.Runtime.MathInput.zero_allowed a⟩
  power := fun _ _ => Number.zero

private def reached (s : String) (kind : ClassEarlyAudit.Initializers.Kind) : Bool :=
  match probe policies (source s) kind with
  | .ok _ => true
  | .error _ => false

theorem sound (s : String) (kind : ClassEarlyAudit.Initializers.Kind)
    (success : reached s kind = true) : Witness policies (source s) kind := by
  unfold reached at success
  split at success
  · rename_i cert _
    exact cert.witnessed
  · contradiction

-- The class is produced by the script. Only then do we enter its
-- constructor and reach the separate, ordinary initializer function.
#guard reached "let C; async function f(){ C=class{ x=await 0; }; } f(); C;" .wait
#guard reached "function* f(){ return class{ x=yield 0; }; } f().next().value;" .yield
#guard reached "function* f(){ return class{ #x=yield; }; } f().next().value;" .yield

private def finished (s : String) (expected : Value) : Bool :=
  match Runner.normal (Runner.runSource policies (source s) 200000 20000) with
  | some (.ok (.normal (some v))) => decide (v = expected)
  | _ => false

-- Presence of either nonterminal below another function need not stop
-- the constructor. Both examples actually construct an instance.
#guard finished "class C{ x=async()=>await 0; } typeof new C().x;" (.string (lit "function"))
#guard finished "class C{ x=function*(){yield 0;}; } new C().x().next().value;" (.number Number.zero)

end Checks.ClassInitializers
