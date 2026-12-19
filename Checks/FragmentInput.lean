import Ecma262.Runtime.StatementAudit.FragmentSource

namespace Checks.FragmentSource
open Ecma262 Grammar Runtime StatementAudit.Fragment

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def read (input : String) (web := false) :=
  checkSource {annexB := web} (input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)

end Checks.FragmentSource
