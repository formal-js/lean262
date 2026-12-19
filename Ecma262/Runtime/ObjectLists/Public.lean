module

public import Ecma262.Runtime.ObjectLists.Copy
public import Ecma262.Runtime.ObjectLists.Lists
public import Ecma262.Runtime.ObjectPublic

@[expose] public section

namespace Ecma262.Runtime.ObjectLists
open ReferenceRecords ObjectPublic
set_option maxRecDepth 8192

inductive Operation where
  | keys | values | entries | names | symbols | assign

def Operation.op : Operation → Op
  | .keys => .ctor .keys
  | .values => .ctor .values
  | .entries => .ctor .entries
  | .names => .ctor .getOwnPropertyNames
  | .symbols => .ctor .getOwnPropertySymbols
  | .assign => .ctor .assign

def effect (δ : Dispatch) (r : Realm) (args : List Value) (operation : Operation) : Effect Value :=
  let first := argument args 0
  match operation with
  | .keys => enumerate δ r first .key
  | .values => enumerate δ r first .value
  | .entries => enumerate δ r first .pair
  | .names => listKeys δ r first false
  | .symbols => listKeys δ r first true
  | .assign => assign δ r first args.tail

variable {δ : Dispatch} {r initial : Realm} {h : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {recv : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem body (arrays : TemplateAudit.Arrays δ) (op : Operation) :
    run δ (implementation r op.op recv args) = effect δ r args op := by
  cases op with
  | keys => exact run_enumerate (kind := .key) arrays
  | values => exact run_enumerate (kind := .value) arrays
  | entries => exact run_enumerate (kind := .pair) arrays
  | names => exact run_listKeys (symbols := false) arrays
  | symbols => exact run_listKeys (symbols := true) arrays
  | assign => exact run_assign (argument args 0)

/-- Read the installed method, call with any receiver, execute the
list algorithm, expose faults and unwind the built-in context. -/
theorem installed (ins : Installed r h) (op : Operation) (recv : Value) (args : List Value) :
    ∃ fn, Link r h op.op fn ∧ ∀ f out,
      Runs dispatch h (publicCall r op.op recv args) f out ↔
        ArrayPublic.observe r fn (effect dispatch r args op) h f out :=
  ObjectPublic.installed ins op.op (by cases op <;> rfl)
    (body (TemplateAudit.ecma initial opts host policy) op)

end Ecma262.Runtime.ObjectLists
