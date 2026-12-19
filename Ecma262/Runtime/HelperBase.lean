module

public import Ecma262.Runtime.Errors

@[expose] public section

namespace Ecma262.Runtime

/-- CreateIteratorFromClosure for the Iterator Helper brand. Starting the
closure only suspends it. The first next call performs the first step. -/
def createIteratorHelper (r : Realm) (state : HelperState) : Program Value := do
  let caller := (← Program.issue .contexts).head?
  let slots : HelperSlots := ⟨r,caller.bind (·.origin),.suspendedStart state⟩
  let obj ← alloc {base := Ordinary.create (some r.iteratorHelperProto), helper := some slots}
  return .object obj

end Ecma262.Runtime
