import Ecma262.Runtime.TailPositionAudit
import Ecma262.Runtime.SourceTest
import Checks.CallAudit

namespace Checks.TailPositionAudit
open Ecma262 Grammar Runtime SourceCode Runtime.TailPositionAudit

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def flags (origin : StrictOrigin) (n : Node) :=
  (Tail.calls n).map fun p =>
    (visit origin n p).any (fun pair => pair.2.tail && Tail.invokes pair.1)

theorem flags_eq (origin : StrictOrigin) (n : Node) :
    flags origin n = (Tail.calls n).map (Tail.isInTailPosition origin n) := by
  simp only [flags,agreement]

def source (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩

def check (input : String) (expected : List Bool) (entry := Entry.module) :=
  SourceTest.checkTree entry (fun n => flags entry.origin n == expected) {} (source input)

theorem witness {input : String} {expected : List Bool} {entry : Entry}
    (yes : check input expected entry = some true) :
    ∃ n, Accepted entry {} (source input) n ∧
      (Tail.calls n).map (Tail.isInTailPosition entry.origin n) = expected := by
  obtain ⟨n,ok,h⟩ := SourceTest.check_some.mp yes
  exact ⟨n,ok,(flags_eq ..).symm.trans (beq_iff_eq.mp h)⟩

-- A source address and a compiler flag are checked together on a real
-- derivation of two successive calls. Only the final step is selected.
open Checks.CallAudit
example (r : Realm) :
    let n := root (concise (optional thisMember (addCall (addCall optProperty))))
    flags .module n = [true,false] ∧
    ∃ c, ScriptSyntax.translateBody r {strict := true} {} n = .ok (.body {code := .return c}) ∧
      c.denote r = optionalChain r (Checks.PatternAudit.rhs.eval r)
        (.named Checks.ClassSyntax.className true) [.call (.done []) false,.call (.done []) true] :=
  ⟨rfl,inner_call_is_not_tail r⟩

-- The outer async/generator boundary and the nearest ordinary body
-- disagree about eligibility in both directions.
#guard check "async function* f(){return g();}" [false] == some true
#guard check "async function* f(){function h(){return g();}}" [true] == some true
#guard check "function f(){async function h(){return g();}}" [false] == some true
#guard check "async function f(){return ()=>g();}" [true] == some true
#guard check "function f(){return async()=>{return g();};}" [false] == some true
#guard check "function f(x=g()){return h();}" [false,true] == some true
#guard check "const f=(x=g())=>x?h():j();" [false,true,true] == some true

-- A static block is strict and still lacks an ordinary tail-call root.
#guard check "class C{static{g();}f(){return h();}}" [false,true] .script == some true
#guard check "class C{static{function f(){return g();}}}" [true] .script == some true
#guard check "class C{[g()](){return h();}}" [false,true] .script == some true
#guard check "class C{get x(){return g();}set x(y){return h();}}" [true,true] .script == some true
#guard check "class C{*x(){return g();}async y(){return h();}}" [false,false] == some true

-- Effects of cleanup and selection on source ranges.
#guard check "function f(){try{return g();}catch{return h();}}" [false,true] == some true
#guard check "function f(){try{}catch(e){return g();}finally{return h();}}" [false,true] == some true
#guard check "function f(){switch(x){case a():return b();default:return c();}}" [false,true,true] == some true
#guard check "function f(){{using x=o;}return g();}" [true] == some true
#guard check "function f(){if(x)return g();using y=o;return h();}" [true,false] == some true
#guard check "function f(){return a()?.b(c());}" [false,true,false] == some true
#guard check "function f(){return f()`x${g()}`;}" [true,false,false] == some true
#guard check "function f(){return g()||h()?x():y();}" [false,false,true,true] == some true

-- The same script fragment inherits strictness only under direct eval.
#guard check "function f(){return g();}" [true] (.eval (some {callerStrict := true})) == some true
#guard check "function f(){return g();}" [false] (.eval none) == some true

end Checks.TailPositionAudit
