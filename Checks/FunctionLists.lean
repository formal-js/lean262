import Checks.SourceParameters

namespace Checks.SourceParameters

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

#guard read .script "const f=function(a){var x=a;return x;};" == some true
#guard read .script "let f=function*([a]){let [x]=a;yield x;return x;};" == some true
#guard read .script "const f=async function(x){'use strict';const z=await x;return z;};" == some true
#guard read .script "let f=async function*(){await using a=f();yield a;};" == some true
#guard read .script "var g=function(){using r=f();return r.x;};" == some true
#guard read .script "let f=function(x){let x=0;return x;};" == none
#guard read .script "let f=function(){var x;const x=3;};" == none
#guard read .module "export const f=function(a){var y=a;let {x}=y;return x;};" == some true
#guard read .module "export default (async function(){await using v=open();return v;});" == some true
#guard read .module "const f=function(){let x;let x;};" == none

end Checks.SourceParameters
