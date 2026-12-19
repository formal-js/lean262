import Ecma262.Runtime.ExpressionCoverage.FunctionBody
import Ecma262.Runtime.ExpressionCoverage.Core
import Checks.CallAudit
import Checks.SimpleAudit
import Checks.AtomSupport

namespace Checks.FunctionBodySupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Runtime.ExpressionCoverage
open Runtime.ExpressionCoverage.FunctionBody
open Checks.ClassSyntax (MatchNT lp rp)
open Checks.SimpleAudit (ret)
open Checks.PatternAudit (spacedThis)
open Checks.CallAudit (dot c opt optCall optional rhsExpr method)
open Checks.AtomSupport (context input_of_parse valid)
open Ecma262.Grammar.ASI (semi)

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

def receiver : MatchNT .MemberExpression [spacedThis,dot,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [spacedThis,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  refine Derivation.call (part := [spacedThis]) (ts := dot::c::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (.token (Checks.ASI.SourceCheck.letter 67 rfl .done) .done))
  prefixRule [spacedThis] leaving (dot::c::rest)
  exact .word rfl .done

def tokens := [ret,spacedThis,dot,c,opt,lp,rp,semi]

def value : MatchNT .ReturnStatement tokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := ret) rfl (.noLT rfl ?_)) rfl next
  refine Derivation.call (part := [spacedThis,dot,c,opt,lp,rp]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact rhsExpr (optional receiver optCall) (rest := semi :: rest) .done

def bare : MatchNT .ReturnStatement [ret,semi] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [ret,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl next

def bodyOf {ts : Grammar.Stream} (s : MatchNT .ReturnStatement ts) : MatchNT .FunctionBody ts := by
  intro ρ args rest out body next
  refine Derivation.call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule ts leaving rest
  refine .take ?_
  iterate 2 prefixRule ts leaving rest
  refine Derivation.call (part := ts) (ts := rest)
    (r := ⟨[(.Return,true)],[.call .ReturnStatement [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    (by intro p b h; simp at h; obtain ⟨rfl,rfl⟩ := h; rfl) ?_ rfl .done
  exact s (rest := rest) .done

def normal : Parse {} .FunctionBody [] tokens := bodyOf value (rest := []) .done

def generatorBody : Parse {} .GeneratorBody [] tokens := by
  firstRule tokens
  exact bodyOf value (rest := []) .done

def asyncBody : Parse {} .AsyncFunctionBody [] tokens := by
  firstRule tokens
  exact bodyOf value (rest := []) .done

def asyncGen : Parse {} .AsyncGeneratorBody [] tokens := by
  firstRule tokens
  exact bodyOf value (rest := []) .done

def asyncBare : Parse {} .AsyncGeneratorBody [] [ret,semi] := by
  firstRule [ret,semi]
  exact bodyOf bare (rest := []) .done

variable (r : Realm) (path : List Nat)

/-- The same return syntax occurs in all four bodies. The ordinary
function inherits strict mode, so only it may make the call in tail
position. Only the async generator awaits the value of the call. -/
def methodCode (tail : Bool) : IR.Exp :=
  .optionalChain (.identifierKey Checks.PatternAudit.rhs.code Checks.ClassSyntax.className true)
    (.call [] tail) []

theorem methodCode_denote (tail : Bool) : (methodCode tail).denote r = method r tail := rfl

def run (tail asyncGenerator : Bool) : ScriptBody :=
  .list [{code := if asyncGenerator then .returnAwait (methodCode tail) else .return (methodCode tail)}]

theorem actual_calls :
    ScriptSyntax.translateBody r {strict := true} {} (root normal) path = .ok (.body (run true false)) ∧
    ScriptSyntax.translateBody r {strict := true} {} (root generatorBody) path = .ok (.body (run false false)) ∧
    ScriptSyntax.translateBody r {strict := true} {} (root asyncBody) path = .ok (.body (run false false)) ∧
    ScriptSyntax.translateBody r {strict := true} {} (root asyncGen) path = .ok (.body (run false true)) ∧
    ScriptSyntax.translateBody r {strict := true} {} (root asyncBare) path =
      .ok (.body (.list [{code := .returnEmpty}])) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem calls {k : NT} {ts : Grammar.Stream} (d : Parse {} k [] ts)
    (m : k ∈ kinds) (test : simple (root d) = true)
    (ok : Valid (context r true) (root d)) (cover : core (root d) = true)
    (direct : ASI.restoreSpans [] (root d) = root d) (tail : Bool) :
    ∃ code, Compiled (context r true) (root d) path tail code := by
  have p : Input (context r true) k (root d) := by
    rw [← direct]
    exact input_of_parse (ctx := context r true) d [] (direct.symm ▸ ok)
  exact compiled p m test
    (fun _ below => core_typed cover below.position (by decide) (by decide)) path tail

theorem all_modes (tail : Bool) :
    (∃ code, Compiled (context r true) (root normal) path tail code) ∧
    (∃ code, Compiled (context r true) (root generatorBody) path tail code) ∧
    (∃ code, Compiled (context r true) (root asyncBody) path tail code) ∧
    (∃ code, Compiled (context r true) (root asyncGen) path tail code) ∧
    (∃ code, Compiled (context r true) (root asyncBare) path tail code) := by
  exact ⟨calls r path normal (by decide) rfl (valid rfl rfl) rfl rfl tail,
    calls r path generatorBody (by decide) rfl (valid rfl rfl) rfl rfl tail,
    calls r path asyncBody (by decide) rfl (valid rfl rfl) rfl rfl tail,
    calls r path asyncGen (by decide) rfl (valid rfl rfl) rfl rfl tail,
    calls r path asyncBare (by decide) rfl (valid rfl rfl) rfl rfl tail⟩

end Checks.FunctionBodySupport
