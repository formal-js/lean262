import Checks.ModuleFragment

namespace Checks.ModuleFragment
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

#guard read "while(x) break; for(const y of ys) use(y); export default 1;" == some true
#guard read "try{g();}catch(e){h(e);}switch(x){case 1:break;default:throw x;}" == some true
#guard read "for await(const x of xs) await x;do;while(false);export {};" == some true
#guard read "try{}finally{break;}" == none
#guard read "while(x) continue nosuch;" == none
end Checks.ModuleFragment
