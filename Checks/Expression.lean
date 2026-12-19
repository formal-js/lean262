import Ecma262.Runtime.Script
namespace Checks.Expression
open Ecma262 Ecma262.Grammar Ecma262.Runtime

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def falsity : Token := ⟨[102,97,108,115,101],false,[]⟩
def bang : Token := ⟨[33],false,[]⟩

/-- Each use must match the first actual production at the current
nonterminal. The token span is the full remaining input. -/
macro "firstRule" span:term : tactic =>
  `(tactic| refine Derivation.call (part := $span) (ts := []) (r := ⟨[],_,.always⟩)
      (List.Mem.head _) (by simp) ?_ rfl .done)

macro "prefixRule" span:term "leaving" tail:term : tactic =>
  `(tactic| refine Derivation.call (part := $span) (ts := $tail) (r := ⟨[],_,.always⟩)
      (List.Mem.head _) (by simp) ?_ rfl .done)

def notFalseRhs (ρ : Env) (tail : Grammar.Stream) :
    Derivation {} (productions {}) ρ
      [.call .AssignmentExpression [.pass .In,.pass .Yield,.pass .Await]]
      (bang :: falsity :: tail) tail := by
  iterate 14 prefixRule [bang,falsity] leaving tail
  refine Derivation.call (part := [bang,falsity]) (ts := tail)
    (r := ⟨[],[.word [33], .call .UnaryExpression [.pass .Yield, .pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  refine .word (t := bang) rfl ?_
  iterate 5 prefixRule [falsity] leaving tail
  refine Derivation.call (part := [falsity]) (ts := tail)
    (r := ⟨[],[.call .Literal []],.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := tail)
    (r := ⟨[],[.token .BooleanLiteral []],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .token (t := falsity) ?_ .done
  refine Derivation.call (part := input falsity.text) (ts := [])
    (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .chars (ps := falsity.text) (ts := []) rfl .done

def notFalse : Parse {} .Expression [.on .In] [bang,falsity] := by
  firstRule [bang,falsity]
  exact notFalseRhs _ []

def semi : Token := ⟨[59],false,[]⟩

def script : Parse {} .Script [] [bang,falsity,semi] := by
  firstRule [bang,falsity,semi]
  refine .take ?_
  iterate 3 firstRule [bang,falsity,semi]
  refine Derivation.call (part := [bang,falsity,semi]) (ts := [])
    (r := ⟨[],[.call .ExpressionStatement [.pass .Yield,.pass .Await]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  firstRule [bang,falsity,semi]
  refine .look rfl ?_
  refine Derivation.call (part := [bang,falsity]) (ts := [semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := semi) rfl .done)
  exact notFalseRhs _ [semi]

theorem evaluates_not_false (r : Realm) :
    Runtime.Syntax.expression r false notFalse =
      .ok (Program.done (.value (.boolean true))) := by rfl

theorem runs_script (r : Realm) (δ : Dispatch) (id : Nat) (h : Heap) :
    ∃ p, ScriptSyntax.evaluate r {} id script = .ok p ∧
      Runs δ h p h (.ok (.normal (some (.boolean true)))) := by
  let ctx := scriptContext r id
  let result := Completion.normal (some (.boolean true))
  refine ⟨withContext ctx (.done result), rfl, ?_⟩
  exact withContext_restores δ h {h with contexts := ctx :: h.contexts} ctx _ _ .done

end Checks.Expression
