import Ecma262.Runtime.EvalEarlyAudit
import Ecma262.Grammar.Chart.Source

namespace Checks.EvalEarlyAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Grammar.SourceCode

/-- A syntax error is recognized only after a successful source parse.
For accepted text the second bit is the actual private-name check for
EvalDeclarationInstantiation, observed separately from the early check. -/
private def examine (text : String) (direct : Option EvalContext)
    (outer : Option PrivateEnv := none) : Option (Bool × Bool) :=
  let src : Source := text.toList.map fun x => ⟨x.val.toNat,by have := x.valid; omega⟩
  let entry := Entry.eval direct
  match Chart.readSource (entry.config {}) .Script [] (by rfl) src 200000 with
  | .ok (some d) =>
    let valid := privateIdentifiersValid d.val (if direct.isSome then outer else none)
    match SourceCode.check entry {} d.val with
    | .ok () => some (true,valid)
    | .error .syntaxError => some (false,valid)
    | _ => none
  | _ => none

private def fn : EvalContext := {inFunction := true}
private def method : EvalContext := {fn with inMethod := true}
private def derived : EvalContext := {method with derivedConstructor := true, callerStrict := true}
private def field : EvalContext := {method with classFieldInitializer := true, callerStrict := true}

#guard examine "new.target;" none == some (false,true)
#guard examine "new.target;" (some fn) == some (true,true)
#guard examine "(()=>new.target)();" (some {}) == some (false,true)
#guard examine "(()=>new.target)();" (some fn) == some (true,true)
#guard examine "function f(){return new.target;}" none == some (true,true)

#guard examine "super.x;" (some fn) == some (false,true)
#guard examine "super.x;" (some field) == some (true,true)
#guard examine "super();" (some method) == some (false,true)
#guard examine "super();" (some derived) == some (true,true)
#guard examine "async()=>super.x;" (some fn) == some (false,true)
#guard examine "async()=>super.x;" (some method) == some (true,true)
#guard examine "({f(){return super.x;}});" none == some (true,true)
#guard examine "({[super.x](){}});" none == some (false,true)
#guard examine "({[super.x](){}});" (some method) == some (true,true)
#guard examine "function f(){super();}" (some derived) == some (false,true)

#guard examine "(()=>arguments)();" (some field) == some (false,true)
#guard examine "arg\\u0075ments;" (some field) == some (false,true)
#guard examine "o.arguments;" (some field) == some (true,true)
#guard examine "({[arguments](){}});" (some field) == some (false,true)
#guard examine "({f(){return arguments;}});" (some field) == some (true,true)
#guard examine "arguments;" (some method) == some (true,true)
#guard examine "arguments;" none == some (true,true)

private def outer : PrivateEnv :=
  .scope (.scope .root [⟨0,lit "#p"⟩]) [⟨1,lit "#p"⟩,⟨2,lit "#q"⟩]
#guard examine "o.#p;" (some method) == some (true,false)
#guard examine "o.#p;" (some method) (some outer) == some (true,true)
#guard examine "o.#p;" none (some outer) == some (false,false)
#guard examine "class C { #p; f(){return this.#p;} }" none == some (true,true)
#guard examine "class C extends o.#p { #p; }" (some method) == some (true,false)
#guard examine "class C extends o.#p { #p; }" (some method) (some outer) == some (true,true)


-- An indirect eval has its own strictness and cannot inherit an outer
-- private environment. A class's heritage sees only outer private names.
#guard examine "with(o){}" none == some (true,true)
#guard examine "with(o){}" (some {callerStrict := true}) == some (false,true)
#guard examine "'use strict'; with(o){}" none == some (false,true)
#guard examine "class C extends o.#p { #p; }" none (some outer) == some (false,false)
#guard examine "function f(){return o.#q;}" (some {}) (some outer) == some (true,true)
#guard examine "function f(){return o.#q;}" none (some outer) == some (false,false)
#guard examine "()=>super();" (some derived) == some (true,true)
#guard examine "()=>super();" (some method) == some (false,true)
#guard examine "(a=arguments)=>a;" (some field) == some (false,true)
#guard examine "({f(a=arguments){}});" (some field) == some (true,true)
#guard examine "class C { [super.x](){} }" (some fn) == some (false,true)
#guard examine "class C { [super.x](){} }" (some method) == some (true,true)


end Checks.EvalEarlyAudit
