import Checks.SourceParameters

namespace Checks.SourceParameters

#guard read .script "function f(a=2){debugger;a++;return a;throw 0;}" == some true
#guard read .script "function f(){'use strict';return 2;}" == some true
#guard read .script "const f=x=>{g(x);return x;};" == some true
#guard read .script "class C{m(){;this.x++;return this.x;}}" == some true
#guard read .module "export default async function*(){yield 1;return 2;}" == some true
#guard read .module "export let f=async()=>{await 0;return;};" == some true
#guard read .module "export class C{m(){throw 1;return 0;}}" == some true

end Checks.SourceParameters
