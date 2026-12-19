module

public import Ecma262.Runtime.ObjectPrototype.Display
public import Ecma262.Runtime.ObjectPublic

@[expose] public section

namespace Ecma262.Runtime.ObjectPrototype
open ReferenceRecords ObjectPublic
open ArrayPublic (observe)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {r initial : Realm} {h : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- These laws start at the installed property on Object.prototype and
cover the Call frame, fault publication and restoration of the caller. -/
def Responds (δ : Dispatch) (r : Realm) (h : Heap) (op : ObjectProtoMethod)
    (recv : Value) (args : List Value) (sem : Effect Value) :=
  ∃ fn, Link r h (.proto op) fn ∧ ∀ f out,
    Runs δ h (publicCall r (.proto op) recv args) f out ↔ observe r fn sem h f out

theorem hasOwn (ins : Installed r h) (recv : Value) (args : List Value) :
    Responds dispatch r h .hasOwnProperty recv args
      (probe dispatch r recv (argument args 0) false) :=
  installed ins (.proto .hasOwnProperty) rfl run_hasOwn

theorem enumerable (ins : Installed r h) (recv : Value) (args : List Value) :
    Responds dispatch r h .propertyIsEnumerable recv args
      (probe dispatch r recv (argument args 0) true) :=
  installed ins (.proto .propertyIsEnumerable) rfl run_enumerable

theorem isPrototypeOf (ins : Installed r h) (recv : Value) (args : List Value) :
    Responds dispatch r h .isPrototypeOf recv args
      (prototype dispatch r recv (argument args 0)) :=
  installed ins (.proto .isPrototypeOf) rfl run_prototype

theorem toLocaleString (ins : Installed r h) (recv : Value) (args : List Value) :
    Responds dispatch r h .toLocaleString recv args (locale dispatch r recv) :=
  installed ins (.proto .toLocaleString) rfl run_locale

theorem toString (ins : Installed r h) (recv : Value) (args : List Value) :
    Responds dispatch r h .toString recv args (display dispatch r recv) :=
  installed ins (.proto .toString) rfl run_display

theorem valueOf (ins : Installed r h) (recv : Value) (args : List Value) :
    Responds dispatch r h .valueOf recv args (identity r recv) :=
  installed ins (.proto .valueOf) rfl run_value

/-- The implementation may expose extra reserved argument positions.
Their values, number and presence are immaterial to this algorithm. -/
theorem reserved (ins : Installed r h) (recv : Value) (args args' : List Value) :
    Runs dispatch h (publicCall r (.proto .toLocaleString) recv args) f out ↔
      Runs dispatch h (publicCall r (.proto .toLocaleString) recv args') f out := by
  obtain ⟨fn,link⟩ := ins.methods (.proto .toLocaleString) rfl
  exact (observed ins link run_locale).trans (observed ins link run_locale).symm

end Ecma262.Runtime.ObjectPrototype
