module

public import Ecma262.Runtime.ArrayLiteralAudit.Spread
public import Ecma262.Runtime.ArrayLiteralAudit.Translation
public import Ecma262.Runtime.ArrayLiteralAudit.Refinement

@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
open Grammar ASI ScriptSyntax LiteralObjects ReferenceRecords
open ArgumentAudit (translateAt followed_done followed_assoc)

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {cfg : Config} {opts : Options}
    {path : List Nat} {f : OperandSite → Syntax.Expr}

/-- The outer Elision production increments the initial counter,
without making another Set call. -/
theorem recursive_hole (i extra : Nat) :
    accumulateOne δ r o (element r f (.holes (extra+1))) i =
      accumulateOne δ r o (element r f (.holes extra)) (i+1) := by
  simp only [accumulateOne,element]
  rw [show i + (extra + 1 + 1) = i+1+(extra+1) by omega]

theorem extend_list (prior : List Slot) (a : Slot) (i : Nat) :
    accumulate δ r o ((prior ++ [a]).map (element r f)) i =
      followed (accumulate δ r o (prior.map (element r f)) i)
        (accumulateOne δ r o (element r f a)) := by
  rw [List.map_append,append]
  congr 1
  funext k
  simp only [List.map_cons,List.map_nil,accumulate,followed_done]

def expression (items : List IR.Element) : Syntax.Expr := {code := .array items}

theorem run_expression (items : List IR.Element) :
    run δ (evalValue r ((expression items).eval r)) = evaluate δ r (items.map (·.denote r)) := by
  simp only [evalValue,expression,IR.Expr.eval,IR.Code.denote,IR.Element.denoteAll_eq,Bind.bind,
    pure,run_bind,run_done,followed_assoc,followed_success]
  have value (x : Value) : run δ (getValue r (.value x)) = success x := run_done _
  simp only [value,followed_done,run_literal]

/-- This statement uses the compiler invoked on a node inside an
expression. Only operand translations at their proper sites are inputs. -/
theorem parsed_execution (d : Parse source .ArrayLiteral params tokens) (path : List Nat) :
    ∃ xs, Layout (root d) path xs ∧
      ∀ δ r opts cfg f tail, Compiles r opts cfg f xs →
        ∃ expr : Syntax.Expr,
          translateAt r opts cfg (root d) path tail = .ok (.expr expr) ∧
          run δ (evalValue r (expr.eval r)) = evaluate δ r (xs.map (element r f)) := by
  obtain ⟨xs,layout⟩ := generated d path
  exact ⟨xs,layout,fun _ r _ _ f tail ok =>
    ⟨expression _,layout.translate ok tail,by rw [run_expression,elements_denote]⟩⟩

def Evaluates (δ : Dispatch) (r : Realm) (opts : Options) (cfg : Config)
    (tree : Node) (path : List Nat) : Effect Value := fun h final out =>
  ∃ expr : Syntax.Expr, translateBody r cfg opts tree path = .ok (.expr expr) ∧
    Runs δ h (evalValue r (expr.eval r)) final out

theorem compiled_execution (translated : translateBody r cfg opts tree path =
    .ok (.expr (expression items))) :
    Evaluates δ r opts cfg tree path = evaluate δ r (items.map (·.denote r)) := by
  funext h final out
  apply propext
  unfold Evaluates
  rw [translated,← run_expression]
  constructor
  · rintro ⟨_,eq,steps⟩
    cases eq; exact steps
  · exact fun steps => ⟨_,rfl,steps⟩

/-- Includes cover-grammar refinements and source-span restoration.
The right side retains allocation, every intermediate heap, exact
iterator history up to failure, and both kinds of completion. -/
theorem source (d : RefinedText sourceCfg .ArrayLiteral params text tree) (path : List Nat) :
    ∃ xs, Layout tree path xs ∧
      ∀ δ r opts cfg f, Compiles r opts cfg f xs →
        Evaluates δ r opts cfg tree path = evaluate δ r (xs.map (element r f)) := by
  obtain ⟨xs,layout⟩ := fromText d path
  refine ⟨xs,layout,fun _ r _ _ f ok => ?_⟩
  rw [← elements_denote r f]
  refine compiled_execution ?_
  unfold translateBody
  rw [d.ready]
  exact layout.translate ok _

end Ecma262.Runtime.ArrayLiteralAudit
