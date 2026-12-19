import Ecma262.Grammar.Chart.Batch

namespace Checks.ChartBatch
open Ecma262 Grammar Grammar.Chart
open Recovery

private def word (p : CodePoint) (line : Bool := false) : Token :=
  ⟨[p],line,if line then [10] else []⟩

private def call : Stream := [word 102 true,word 40,word 41]
private def calls : Stream := (List.replicate 12 call).flatten

-- A single mask covers all twelve sites including the final EOF. An
-- earlier hint is never manufactured when recovery starts further in.
#guard batch calls 3 == [36,33,30,27,24,21,18,15,12,9,6,3]
#guard batch calls 30 == [36,33,30]
#guard batch calls 36 == [36]

private def src (s : String) : Source :=
  s.toList.map (fun ch => ⟨ch.val.toNat,by have := ch.valid; omega⟩)

private def two := (call ++ call)
private def trial (s : String) (ts : Stream) (first : Nat) :=
  (retry {} .Script [] rfl (src s) 200000 1 ts first).isSome

-- The original single try cannot finish, the extra candidate can.
#guard !(attempt {} .Script [] rfl (src "\nf()\nf()") 200000 1 [3]).isSome
#guard trial "\nf()\nf()" two 3
#guard trial "1\n2\n3" [word 49,word 50 true,word 51 true] 1
#guard batch (call ++ [word 125,word 120 true,word 91,word 48,word 93]) 0 == [8,3,0]

-- Untrusted token hints cannot manufacture a line terminator. An
-- empty-statement insertion after an if header is also forbidden.
#guard !trial "f()f()" two 3
#guard !trial "if(x)\nf()" (input [105,40,120,41] ++ call) 4

end Checks.ChartBatch
