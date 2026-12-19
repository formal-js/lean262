import Ecma262.Runtime.Tail.Positions
import Ecma262.Runtime.SourceTest

namespace Checks.TailPositions
open Ecma262 Grammar Runtime SourceCode

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def source (s : String) : Source :=
  s.toList.map fun c => ⟨c.val.toNat, by have := c.valid; omega⟩

def marks (entry : Entry) (root : Node) :=
  (Tail.calls root).map (Tail.isInTailPosition entry.origin root)

def check (s : String) (expected : List Bool) (entry := Entry.module) :=
  SourceTest.checkTree entry (fun n => marks entry n == expected) {} (source s)

theorem witnessed {input : String} {expected : List Bool} {entry : Entry}
    (yes : check input expected entry = some true) :
    ∃ root, Accepted entry {} (source input) root ∧ marks entry root = expected := by
  obtain ⟨n,ok,h⟩ := SourceTest.check_some.mp yes
  exact ⟨n,ok,beq_iff_eq.mp h⟩

#guard check "function f(){return g();}" [false] .script == some true
#guard check "function f(){'use strict';return g();}" [true] .script == some true
#guard check "function f(){g();return g();}" [false,true] == some true
#guard check "function f(){return x()?a():b();}" [false,true,true] == some true
#guard check "function f(){return a()&&b();}" [false,true] == some true
#guard check "const f=x=>a()??b();" [false,true] == some true
#guard check "function f(){return (a(),b());}" [false,true] == some true
#guard check "function f(){return g(h());}" [true,false] == some true
#guard check "function f(){return g()?.();}" [false,true] == some true
#guard check "function f(){return g()();}" [true,false] == some true
#guard check "function f(){return tag`a`;}" [true] == some true
#guard check "function f(){try{return g();}finally{return h();}}" [false,true] == some true
#guard check "function* f(){return g();}" [false] == some true
#guard check "async function f(){return g();}" [false] == some true
#guard check "const f=async()=>g();" [false] == some true
#guard check "function f(){using x=o;return g();}" [false] == some true
#guard check "function f(){for(using x=o;;)return g();}" [true] == some true
#guard check "function f(){for(const x of xs)return g();}" [false] == some true
#guard check "function f(){for(const x in xs)return g();}" [true] == some true

end Checks.TailPositions
