module

public import Ecma262.Runtime.ArrayCopy.Trace

@[expose] public section

namespace Ecma262.Runtime.ArrayCopy
open ReferenceRecords Flatten
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {h : Heap} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {recv : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem installed_concat (ins : Installed r h) :
    ∃ fn, Link r h (lit "concat") 1 (.array .concat) fn ∧
      ∀ final out, Runs dispatch h (publicCall r (lit "concat") recv args) final out ↔
        ArrayPublic.observe r fn (concat dispatch r recv args) h final out :=
  ArrayPublic.all_methods ins (by decide +kernel) run_concat

theorem installed_slice (ins : Installed r h) :
    ∃ fn, Link r h (lit "slice") 2 (.array .slice) fn ∧
      ∀ final out, Runs dispatch h (publicCall r (lit "slice") recv args) final out ↔
        ArrayPublic.observe r fn (slice dispatch r recv (argument args 0) (argument args 1))
          h final out :=
  ArrayPublic.all_methods ins (by decide +kernel) run_slice

end Ecma262.Runtime.ArrayCopy
