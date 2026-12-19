module

public import Ecma262.Runtime.ComparisonAudit.PrivateNames

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open Grammar ScriptSyntax ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def booleanResult (p : Effect Bool) : Effect Operand :=
  followed p fun b => success (.value (.boolean b))

theorem boolean_result (δ : Dispatch) (p : Program Bool) :
    run δ (booleanEval p) = booleanResult (run δ p) := by
  simp only [booleanEval,Bind.bind,pure,run_bind,run_done,OperatorsAudit.followed_assoc,
    followed_success,booleanResult]

def Evaluates (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
    (n : Node) (p : Dispatch → Effect Bool) : Prop :=
  ∃ x : Syntax.Expr, compile r opts n path cfg tail = .ok (.expr x) ∧
    x.target = .invalid ∧ x.isIdentifierRef = false ∧
    ∀ δ h f out, Runs δ h (x.eval r) f out ↔ booleanResult (p δ) h f out

def nextLevel : NT → NT
  | .EqualityExpression => .RelationalExpression
  | _ => .ShiftExpression

/-- Inversion result including inherited attributes. In a chain the
reference and tail position survive. In each operator production both
child tails are false and a normal result can only be a Boolean. -/
inductive View (c : Config) : NT → Node → Prop where
  | chain {nt ts ρ child}
      (level : Node.symbol child = some (nextLevel nt))
      (pass : ∀ r opts cfg path tail x,
        compile r opts child (0::path) cfg tail = .ok (.expr x) →
        compile r opts (.production nt ts ρ [child]) path cfg tail = .ok (.expr x)) :
      View c nt (.production nt ts ρ [child])
  | binary {op : ComparisonOp} {ts ρ lhs mid rhs}
      (word : spelling mid = symbol op)
      (first : Node.symbol lhs = some (category op))
      (last : Node.symbol rhs = some (nextLevel (category op)))
      (enabled : op = .member → ρ Param.In = true)
      (meaning : ∀ r opts cfg path tail x y,
        compile r opts lhs (0::path) cfg false = .ok (.expr x) →
        compile r opts rhs (2::path) cfg false = .ok (.expr y) →
        Evaluates r opts cfg path tail (.production (category op) ts ρ [lhs,.terminal mid,rhs])
          (fun δ => comparison δ r (x.eval r) op (y.eval r))) :
      View c (category op) (.production (category op) ts ρ [lhs,.terminal mid,rhs])
  | privateName {ts ρ tok mid rhs}
      (d : Parse c .PrivateIdentifier [] (input (Token.text tok)))
      (word : spelling mid = symbol .member)
      (last : Node.symbol rhs = some .ShiftExpression)
      (enabled : ρ Param.In = true)
      (meaning : ∀ r opts cfg path tail id y,
        identifierStringValue (.token .PrivateIdentifier tok [root d]) = some id →
        compile r opts rhs (2::path) cfg false = .ok (.expr y) →
        Evaluates r opts cfg path tail (.production .RelationalExpression ts ρ
          [.token .PrivateIdentifier tok [root d],.terminal mid,rhs]) fun δ =>
          followed (evaluateValue δ r (y.eval r)) fun v => followed (expectObject v) (branded id)) :
      View c .RelationalExpression (.production .RelationalExpression ts ρ
        [.token .PrivateIdentifier tok [root d],.terminal mid,rhs])

private theorem reset {c : Config} {ρ : Env} {xs : Source}
    (d : Derivation c (productions c) ρ [.call .PrivateIdentifier []] (input xs) []) :
    ∃ p : Parse c .PrivateIdentifier [] (input xs), d.forest = [root p] := by
  generalize input xs = stream at d ⊢
  cases d with
  | call rule enabled sub check done =>
    cases done
    have same {ts : Stream} (p : Parse c .PrivateIdentifier [] ts) : p.forest = [root p] := by
      cases p with
      | call _ _ _ _ last => cases last; simp only [root,Derivation.forest,List.append_nil]
    refine ⟨.call rule enabled sub check .done,?_⟩
    rw [← same]
    rfl

private theorem binary {c : Config} {ρ : Env} {ts rest part : Stream} {op : ComparisonOp}
    {l r : List Argument}
    (enabled : op = .member → ρ Param.In = true)
    (d : Derivation c (productions c) ρ [.call (category op) l,.word (symbol op),
      .call (nextLevel (category op)) r] ts rest) :
    View c (category op) (.production (category op) part ρ d.forest) := by
  cases d with
  | call _ _ _ _ next =>
    cases next with
    | word eq next =>
      cases next with
      | call _ _ _ _ done =>
        cases done
        refine .binary (op := op) (by simpa [spelling] using eq) rfl rfl enabled ?_
        intro realm opts cfg path tail x y first last
        refine ⟨_,compile_comparison tail (by simpa [spelling] using eq) first last,rfl,rfl,?_⟩
        intro δ h f out
        change run δ (booleanEval (compareExpression realm (x.eval realm) op (y.eval realm)))
          h f out ↔ _
        rw [boolean_result,run_compare]

private theorem private_case {c : Config} {ρ : Env} {ts rest part : Stream}
    {r : List Argument} (enabled : ρ Param.In = true)
    (d : Derivation c (productions c) ρ [.token .PrivateIdentifier [],.word [105,110],
      .call .ShiftExpression r] ts rest) :
    View c .RelationalExpression (.production .RelationalExpression part ρ d.forest) := by
  cases d with
  | token sub next =>
    obtain ⟨p,tree⟩ := reset sub
    cases next with
    | word eq next =>
      cases next with
      | call _ _ _ _ done =>
        cases done
        simp only [Derivation.forest,tree]
        refine .privateName p (by simpa [spelling,symbol] using eq) rfl enabled ?_
        intro realm opts cfg path tail id y name last
        refine ⟨_,compile_private tail name (by simpa [spelling,symbol] using eq) last,rfl,rfl,?_⟩
        intro δ h f out
        change run δ (booleanEval (privateIn realm id (y.eval realm))) h f out ↔ _
        rw [boolean_result,run_private]


private theorem single {c : Config} {ρ : Env} {ts rest part : Stream} {nt : NT}
    {l : List Argument} (kind : nt = .RelationalExpression ∨ nt = .EqualityExpression)
    (d : Derivation c (productions c) ρ [.call (nextLevel nt) l] ts rest) :
    View c nt (.production nt part ρ d.forest) := by
  cases d with
  | call _ _ _ _ done =>
    cases done
    refine .chain rfl ?_
    intro realm opts cfg path tail x first
    have ps : ∀ n : Node, compile realm opts n (0::path) cfg tail = .ok (.expr x) →
        pieces realm opts nt [n] path cfg tail = .ok [.expr x] := by
      intro n sub
      unfold compile at sub
      rcases kind with rfl|rfl <;> cases tail <;>
        simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
          List.mapM_cons,List.mapM_nil] <;> erw [sub] <;> rfl
    specialize ps _ first
    rcases kind with rfl|rfl
    all_goals
      conv =>
        lhs; whnf; arg 2
        change pieces realm opts _ [_] path cfg tail
        rw [ps]
      rfl

/-- Exhaustion of both generated productions including the chain rules
and the two +In guards. No operator spelling, assumed rule index, or
external parser is needed to obtain the view. -/
theorem parsed {c : Config} {nt : NT} {args : List Argument} {tokens : Stream}
    (d : Parse c nt args tokens) (kind : nt = .RelationalExpression ∨ nt = .EqualityExpression) :
    View c nt (root d) := by
  cases d with
  | @call _ rule _ _ _ _ _ _ row enabled sub _ done =>
    cases done
    rcases kind with rfl|rfl
    · change rule ∈ rulesRelationalExpression at row
      simp only [rulesRelationalExpression,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact single (.inl rfl) sub
      · exact binary (op := .lt) (by intro h; cases h) sub
      · exact binary (op := .gt) (by intro h; cases h) sub
      · exact binary (op := .le) (by intro h; cases h) sub
      · exact binary (op := .ge) (by intro h; cases h) sub
      · exact binary (op := .instanceOf) (by intro h; cases h) sub
      · exact binary (op := .member) (fun _ => enabled _ _ (.head _)) sub
      · exact private_case (enabled _ _ (.head _)) sub
    · change rule ∈ rulesEqualityExpression at row
      simp only [rulesEqualityExpression,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl|rfl|rfl|rfl|rfl
      · exact single (.inr rfl) sub
      · exact binary (op := .equal) (by intro h; cases h) sub
      · exact binary (op := .notEqual) (by intro h; cases h) sub
      · exact binary (op := .strict) (by intro h; cases h) sub
      · exact binary (op := .notStrict) (by intro h; cases h) sub

end Ecma262.Runtime.ComparisonAudit
