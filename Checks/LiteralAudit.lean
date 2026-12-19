import Ecma262.Runtime.LiteralAudit
import Ecma262.Runtime.SourceBounds
import Ecma262.Grammar.Chart
import Checks.StrictMode

namespace Checks.LiteralAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.LiteralAudit ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The executable chart must first produce an actual derivation. An
unsuccessful search does not count as strict rejection. -/
private def probe (ps : Source) (v : Value) (restricted : Bool := false) : Bool :=
  match Chart.parse {} .PrimaryExpression [] [{text := ps}] 200000 with
  | .error _ => false
  | .ok p =>
    match (root p).children with
    | [.production .Literal _ _ [n]] =>
      let value := literalValue (fun _ _ => false)
      let strict := ExpressionErrors.checkPrimary true false false n
      decide (value false n = some v) &&
        match strict with
        | .ok () => !restricted && decide (value true n = some v)
        | .error .syntaxError => restricted && (value true n).isNone
        | _ => false
    | _ => false

#guard probe [110,117,108,108] .null
#guard probe [116,114,117,101] (.boolean true)
#guard probe [102,97,108,115,101] (.boolean false)
#guard probe [48,120,65,95,70] (.number (Number.ofInt 175))
#guard probe [48,79,55,95,55,110] (.bigint 63)
#guard probe [48,98,49,95,48,110] (.bigint 2)
#guard probe [49,95,48,46,48,95,53,69,43,48,95,50] (.number (Number.ofInt 1005))
#guard probe [48,55] (.number (Number.ofInt 7)) true
#guard probe [48,56,46,48] (.number (Number.ofInt 8)) true
#guard probe [34,92,51,55,55,92,56,34] (.string ⟨[255,56],by decide⟩) true
#guard probe [39,92,48,92,13,10,92,120,70,70,39] (.string ⟨[0,255],by decide⟩)
#guard probe [34,92,117,68,56,48,48,92,117,123,49,48,48,48,48,125,34]
  (.string ⟨[0xD800,0xD800,0xDC00],by decide⟩)
#guard probe [34,8232,8233,0xDFFF,0x10FFFF,34]
  (.string ⟨[8232,8233,0xDFFF,0xDBFF,0xDFFF],by decide⟩)

def big : Token := {text := [49,95,48,110]}

def ten : Parse {} .NumericLiteral [] (input big.text) := by
  refine .call (part := input big.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine .call (part := input big.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine .call (part := input [49]) (ts := input [95,48,110]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [49]) (ts := input [95,48,110]) rfl .done) rfl ?_
  refine .call (part := input [95]) (ts := input [48,110]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [95]) (ts := input [48,110]) rfl .done) rfl ?_
  refine .call (part := input [48]) (ts := input [110]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl ?_
  · exact .call (part := input [48]) (ts := input [110]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [48]) (ts := input [110]) rfl .done) rfl .done
  exact .call (part := input [110]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [110]) (ts := []) rfl .done) rfl .done

def bigExpression := expression (nt := .NumericLiteral) (by decide) big ten []

theorem bigint_execution (r : Realm) (opts : Options) (path : List Nat)
    (δ : Dispatch) (h : Heap) :
    ∃ program, translateExpression r opts {strict := true} (root bigExpression) path = .ok program ∧
      Runs δ h program h (.ok (.value (.bigint 10))) := by
  unfold bigExpression
  rw [from_token (nt := .NumericLiteral) (by decide) big ten (expression_spine (nt := .NumericLiteral) (by decide) big ten [])]
  exact ⟨_,rfl,.done⟩

def escaped : Token := {text := [34,92,56,34]}
def escapeExpression :=
  expression (nt := .StringLiteral) (by decide) escaped Checks.AnnexC.earlier []

theorem module_rejects (r : Realm) (opts : Options) :
    translateExpression r opts {} (root escapeExpression) =
      .ok (.done (.value (.string (lit "8")))) ∧
    translateExpression r opts {moduleGoal := true} (root escapeExpression) =
      .error .syntaxError := by
  have lift := from_token (nt := .StringLiteral) (by decide) escaped Checks.AnnexC.earlier
    (expression_spine (nt := .StringLiteral) (by decide) escaped Checks.AnnexC.earlier []) r opts
  unfold escapeExpression
  constructor <;> rw [lift] <;> rfl

open SourceBounds

/-- Even a Module goal may admit a syntactically valid, oversized
quoted literal. Executing the translated expression is then blocked. -/
theorem overflow (r : Realm) (opts : Options) (n : Nat) (large : 2^53 ≤ n) :
    ∃ p : Quotation n, ∃ e,
      translateExpression r opts {moduleGoal := true} (root
        (expression (nt := .StringLiteral) (by decide) (value n) p [])) = .ok e ∧
      ∀ (δ : Dispatch) (h final : Heap) out, ¬ Runs δ h e final out := by
  obtain ⟨p,_,decoded,valid,_⟩ := SourceBounds.literal n {} rfl
  refine ⟨p,(({code := literalCode n} : Syntax.Expr).eval r),?_,no_evaluation large⟩
  rw [from_token (nt := .StringLiteral) (by decide) (value n) p
    (expression_spine (nt := .StringLiteral) (by decide) (value n) p [])]
  rw [string_program _ (value n) p decoded (valid _)]
  rfl

end Checks.LiteralAudit
