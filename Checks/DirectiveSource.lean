import Ecma262.Runtime.StatementAudit.FragmentSource
import Ecma262.Runtime.ModuleCoverage.Fragment

namespace Checks.DirectiveSource
open Ecma262 Grammar Runtime

def script (input : String) :=
  StatementAudit.Fragment.checkSource {} (input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)

def modText (input : String) :=
  ModuleCoverage.Fragment.checkSource {} (input.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)

#guard script "const f=function(a){'use strict';return x=>x+a;};" == some true
#guard script "const f=async (a)=>{'use strict';return await a;};" == some true
#guard script "let o={m(){'use strict';return 1;}};" == some true
#guard script "const f=()=>{'a';'use strict';return {m(x){return x;}};};" == some true
#guard script "let a=function(){'use strict';delete x;};" == none
#guard script "let a=function(){'use strict';return eval=>eval;};" == none
#guard script "let o={m(a=1){'use strict';return a;}};" == none
#guard modText "export default function(){'use strict';return this;}" == some true
#guard modText "export default async()=>{'use strict';return 2;};" == some true

end Checks.DirectiveSource
