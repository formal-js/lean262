import Checks.SourceParameters

namespace Checks.SourceParameters
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

#guard read .script "function f(a){let x=a;{let x=1;{var y=x;}}return y;}" == some true
#guard read .script "let f=function(){'use strict';{using x=open();return g(x);}};" == some true
#guard read .script "const f=a=>{while(a)if(a--)return a;else throw a;};" == some true
#guard read .script "class C{m(){do if(x)return 1;while(y);return 2;}}" == some true
#guard read .script "class C{static{{let x=1;this.x=x;}while(false);}}" == some true
#guard read .module "export default async function(){await using v=f();{let w=await v;return w;}}" == some true
#guard read .module "export function* g(){while(a)yield a--;{const z=1;return z;}}" == some true
#guard read .module "export const x={get a(){{var x=2;}return x;}};" == some true
#guard read .script "function f(){let x;{{var x;}}}" == none
#guard read .module "function f(){{let x;var x;}}" == none
#guard read .script "function f(){{break;}}" == none

end Checks.SourceParameters
