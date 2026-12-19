module

public import Ecma262.Runtime.BufferConstructors.Inheritance

@[expose] public section

/-!
# ArrayBuffer and SharedArrayBuffer

The constructor and instance requirements are checked in Installation,
Dispatch, Creation and Inheritance. Shared allocation uses the runtime's
direct length-block write. Sharing.Allocation.draft and strict_no_normal
record the separate literal reading of the ill-typed call.

Resize.standard_iff characterizes an unhandled resize. Growth.first
constructs a single-attempt execution and Growth.finished describes every
completed retry sequence under the default hook. These are local memory
events, subject to the joint memory-model constraints.

The two informative guidelines supply no 1 GiB precondition or allocation
guarantee. Each allocation choice is made by the existing host at its
specified step. No in-place implementation strategy is required.
-/
