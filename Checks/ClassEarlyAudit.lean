import Ecma262.Runtime.ClassEarlyAudit
import Ecma262.Runtime.SourceDecision
import Checks.ClassSyntax

namespace Checks.ClassEarlyAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Grammar.ClassEarlyAudit
open Checks.ClassSyntax (atPath mixedScript mixedTree xName duplicateScript)

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def tail (script : Node) (present : (Checks.ClassSyntax.atPath? script [2,0,0,0,0,0]).isSome) :=
  atPath script [2,0,0,0,0,0] present

def mixedBody := atPath (root mixedScript) [1,2,0,0,0,0,0]
def mixedTail := tail (root mixedScript) (by decide +kernel)

theorem generated : Rules mixedTail mixedBody :=
  (rules_iff (by rfl)).mp (by decide +kernel)

theorem duplicate :
    ¬Paired (privateBoundIdentifiers (atPath (root duplicateScript) [1,2,0,0,0,0,0]))
      (bindings (atPath (root duplicateScript) [1,2,0,0,0,0,0])) := by
  intro ok
  obtain ⟨_,static,getter,_⟩ := ok xName (by decide +kernel)
  change Classes.Binding.mk xName (some .getter) static ∈
    [⟨xName,none,false⟩,⟨xName,none,false⟩] at getter
  simp at getter

/-- Real mixed class derivation, traversed by the compiler, including the
static block and a new private field shadowing any same-spelled outer one. -/
theorem mixed (r : Realm) (δ : Dispatch) (h final : Heap) (env outer : PrivateEnv)
    (run : Runs δ h (ClassDefinition.privateScope (some outer) ((mixedTree r.browser).denote r))
      final (.ok env)) :
    ScriptSyntax.translatedScript r {} {} (root mixedScript) =
      .ok (Checks.ClassSyntax.declared (mixedTree r.browser)) ∧
    (∃ p, env.resolve xName = some p ∧ p.description = xName ∧
      h.nextPrivateName ≤ p.id ∧ p.id < final.nextPrivateName) ∧
    ∀ s, s ≠ xName → env.resolve s = outer.resolve s := by
  have keys := Runtime.ClassEarlyAudit.resolution (body := mixedBody) rfl rfl run
  refine ⟨Checks.ClassSyntax.translate_mixed r,(keys xName).1 (by exact .head _),?_⟩
  intro s other
  exact (keys s).2 (fun h => other (List.mem_singleton.mp h))

private def status (s : String) (entry : SourceCode.Entry := .script) : Option (Bool × Bool) :=
  let src : Source := s.toList.map fun c => ⟨c.val.toNat,by have := c.valid; omega⟩
  match SourceDecision.totalAccepted entry {} src with
  | .yes n _ => some (n.contains .AwaitExpression,n.contains .YieldExpression)
  | .no _ => none

-- The results below are from the total source decision, including
-- lexical context, supplemental parses, ASI, and all early error checks.
#guard (status "class C { m(o){return #x in o;} #x; }").isSome
#guard (status "class C { m(o){return o?.#x;} #x; }").isSome
#guard (status "class C { m(o){return o().#x;} #x; }").isSome
#guard (status "class C { m(o){return o.#x;} #x; }").isSome
#guard (status "class C { #x; m(o){return o?.#y;} }").isNone
#guard (status "class C { [obj.#x](){ } #x; }").isSome
#guard (status "class C extends obj.#x { #x; }").isNone
#guard (status "class A { f=class C extends obj.#x { #x; }; #x; }").isSome
#guard (status "class C { static get #x(){} static set #\\u0078(v){} }").isSome
#guard (status "class C { static get #x(){} set #\\u0078(v){} }").isNone
#guard (status "class C { get #x(){} set #x(v){} #x; }").isNone
#guard (status "class C { #\\u0063onstructor; }").isNone
#guard (status "class C { 'constructor'(){} constr\\u0075ctor(){} }").isNone
#guard (status "class C { static ['prototype']; ['constructor']; }").isSome
#guard (status "class C { static 'prototype'(){} }").isNone
#guard (status "class C extends B { constructor(x=super()){} }").isSome
#guard (status "class C { constructor(x=super()){} }").isNone
#guard (status "class C extends B { m(x=super()){} }").isNone
#guard (status "class C extends B { static x=()=>super(); }").isNone
#guard (status "class C extends B { static x=()=>super.m(); }").isSome
#guard (status "class C { x=()=>arguments; }").isNone
#guard (status "class C { x=function(){return arguments;}; }").isSome
#guard (status "class C { x=class { [arguments](){} }; }").isNone
#guard (status "class C { x=class { m(){return arguments;} }; }").isSome
#guard (status "outer:while(true){class C{static{break outer;}}}").isNone
#guard (status "outer:while(true){class C{static{continue outer;}}}").isNone
#guard (status "while(true){class C{static{break;}}}").isNone
#guard (status "class C{static{outer:while(true){continue outer;}}}").isSome
#guard (status "class C{static{a:a:;}}").isNone
#guard (status "class C{static{function f(){} var f;}}").isSome
#guard (status "class C{static{function f(){} let f;}}").isNone
#guard (status "class C{static{await 0;}}").isNone
#guard (status "class C{static{async function f(){await 0;}}}").isSome

-- Pinned production 24920 propagates both surrounding flags to Initializer.
-- These are syntax checks only, with no claim about suspension at runtime.
#guard status "class C{ x=await 0; }" .module == some (true,false)
#guard status "async function f(){class C{ x=await 0; }}" == some (true,false)
#guard status "function* f(){class C{ x=yield 0; }}" == some (false,true)

end Checks.ClassEarlyAudit
