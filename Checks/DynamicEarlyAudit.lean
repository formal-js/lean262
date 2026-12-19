import Ecma262.Runtime.DynamicEarlyAuditStored

namespace Checks.DynamicEarlyAudit
open Ecma262 Grammar SourceCode Grammar.DynamicEarlyAudit Runtime Runtime.DynamicEarlyAudit
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private inductive Probe where
  | ok (same : Bool)
  | error (why : Diagnostic)
  deriving DecidableEq, Repr

private def result (kind : DynamicKind) (p : List JSString) (b : JSString) : Option Probe := do
  let s ← assemble kind p b
  return match analyze {} s with
    | .error issue => .error issue
    | .ok trees => .ok (aligned trees)

private def all (p : List JSString) (b : JSString) (expect : Probe) :=
  [DynamicKind.normal,.generator,.asynchronous,.asyncGenerator].all fun k =>
    result k p b == some expect

#guard all [] (lit "") (.ok true)
#guard result .normal [lit "x",lit "y=2"] (lit "return x+y") == some (.ok true)
#guard result .asyncGenerator [lit "x",lit "x"] (lit "return x;") == some (.ok true)
#guard all [lit "x",lit "x"] (lit "'use strict'") (.error ⟨.expression,.early⟩)
#guard all [lit "x=0",lit "x"] (lit "") (.error ⟨.parameters,.early⟩)
#guard all [lit "x=0"] (lit "'use strict'") (.error ⟨.expression,.early⟩)
#guard all [lit "x"] (lit "let x;") (.error ⟨.expression,.early⟩)
#guard result .generator [lit "x"] (lit "var x;") == some (.ok true)
-- The body directive matters at the third ParseText. The two
-- fragments have independently passed their own checks.
#guard all [lit "arguments"] (lit "'use strict';") (.error ⟨.expression,.early⟩)
#guard all [lit "ev\\u0061l"] (lit "'use strict';") (.error ⟨.expression,.early⟩)
#guard all [lit "eval"] (lit "'use strict'") (.error ⟨.expression,.early⟩)
#guard all [lit "/*"] (lit "*/ ) {") (.error ⟨.parameters,.grammar⟩)
#guard result .asynchronous [] (lit "return super.x;") == some (.error ⟨.expression,.early⟩)
#guard all [] (lit "return o.#x;") (.error ⟨.expression,.privateNames⟩)
#guard all [lit "x // comment"] (lit "'use strict'; return x // final") (.ok true)
#guard result .normal [lit "{x:y=1}",lit "...zs"] (lit "return [y,...zs]") == some (.ok true)
#guard result .asyncGenerator [lit "x=() => {return 1;}"] (lit "return x()") == some (.ok true)
#guard result .asynchronous [lit "a = /x/"] (lit "return /y/.test(a);") == some (.ok true)
#guard result .generator [lit "x=/(/"] (lit "break;") == some (.error ⟨.parameters,.regexp⟩)
#guard result .asyncGenerator [] (lit "return /(/") == some (.error ⟨.body,.regexp⟩)
#guard all [] (lit "break;") (.error ⟨.body,.early⟩)
#guard result .generator [lit "eval"] (lit "'use strict';with(x){}") == some (.error ⟨.body,.early⟩)
#guard all [lit "x"] (lit "if (") (.error ⟨.body,.grammar⟩)
#guard result .normal [lit "#!x"] (lit "") == some (.error ⟨.parameters,.grammar⟩)
#guard result .normal [lit "x"] (lit "return new.target") == some (.ok true)
#guard result .asynchronous [lit "x"] (lit "return\n{x}") == some (.ok true)
#guard result .generator [lit "x"] (lit "return (() => x)()") == some (.ok true)

-- Both Await and Yield matter to the parameter grammar and to the
-- restrictions applied to the enclosing function expression.
#guard result .normal [lit "yield",lit "await"] (lit "return await+yield") == some (.ok true)
#guard result .generator [lit "x=yield 0"] (lit "yield x") == some (.error ⟨.expression,.early⟩)
#guard result .generator [lit "await"] (lit "yield await") == some (.ok true)
#guard result .asynchronous [lit "x=await 0"] (lit "return x") == some (.error ⟨.expression,.early⟩)
#guard result .asynchronous [lit "yield"] (lit "return await yield") == some (.ok true)
#guard result .asyncGenerator [lit "x=await 0"] (lit "") == some (.error ⟨.expression,.early⟩)
#guard result .asyncGenerator [lit "x=yield 0"] (lit "") == some (.error ⟨.expression,.early⟩)
#guard result .asyncGenerator [] (lit "yield await 1") == some (.ok true)
#guard result .asyncGenerator [] (lit "await using resource=null; yield resource;") == some (.ok true)

-- Adversarial boundaries. Only the intended scanner positions count.
#guard result .normal [lit "x = '/*'"] (lit "return '*/'") == some (.ok true)
#guard result .generator [lit "x = /[)]/"] (lit "yield x") == some (.ok true)
#guard result .asyncGenerator [lit "x = `)${1}`"] (lit "yield `}${x}`") == some (.ok true)
#guard result .asynchronous [lit "x = 8 / 2 /*)*/"] (lit "return x") == some (.ok true)
#guard result .normal [lit "a=(()=>{return\n1})()"] (lit "return a") == some (.ok true)
#guard result .normal [lit "x // )\r"] (lit "return x\r") == some (.ok true)
#guard result .normal [lit "a=2 /*"] (lit "*/ ) { return 1") == some (.error ⟨.parameters,.grammar⟩)

-- The draft's deliberately split example. The assembled expression
-- parses and passes the expression checks in isolation.
private def assembledOnly (k : DynamicKind) : Bool :=
  (assemble k [lit "/*"] (lit "*/ ) {")).any (fun src => whole {} src)

#guard [DynamicKind.normal,.generator,.asynchronous,.asyncGenerator].all assembledOnly

end Checks.DynamicEarlyAudit
