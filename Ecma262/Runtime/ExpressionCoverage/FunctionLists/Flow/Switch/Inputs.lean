module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Rows

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open StatementAudit.Switch (web)

/-- Index the evidence by the entire child list, including terminals.
Case selectors never inherit tail position. Clause bodies, either side
of default, inherit it exactly when the switch itself does. -/
inductive Inputs (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (k : NT) (full : List Node) (tail : Bool) :
    Nat → List Node → List Piece → Prop where
  | done : Inputs r opts cfg path k full tail i [] []
  | word (more : Inputs r opts cfg path k full tail (i+1) xs ps) :
      Inputs r opts cfg path k full tail i (.terminal t :: xs) (.word (Node.terminal t).text :: ps)
  | pass (on : Tail.child k full i = true) (code : compile r opts x (i::path) cfg tail = .ok p)
      (more : Inputs r opts cfg path k full tail (i+1) xs ps) : Inputs r opts cfg path k full tail i (x::xs) (p::ps)
  | skip (off : Tail.child k full i = false) (code : compile r opts x (i::path) cfg false = .ok p)
      (more : Inputs r opts cfg path k full tail (i+1) xs ps) : Inputs r opts cfg path k full tail i (x::xs) (p::ps)

variable {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List Piece} {full : List Node} {p q : ScriptBody}
  {k j : NT}

private def gather (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (k : NT) (full : List Node) (tail : Bool)
    (i : Nat) (xs : List Node) :=
  ((Node.foldChildren (compileNode r opts) xs).zipIdx i).mapM fun (f,j) =>
    f (j::path) cfg (Tail.child k full j && tail)

private theorem Inputs.gathered (h : Inputs r opts cfg path k full tail i xs ps) :
    gather r opts cfg path k full tail i xs = .ok ps := by
  induction h with
  | done => rfl
  | word _ ih =>
    unfold gather at *
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [ih]
    rfl
  | pass bit code _ ih | skip bit code _ ih =>
    unfold gather at *
    unfold compile at code
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [ih,bit,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,code]
    rfl

theorem Inputs.compiled (h : Inputs r opts cfg path k xs tail 0 xs ps) (valid : (k == .IfStatement) = false) :
    pieces r opts k xs path cfg tail = .ok ps := by
  have a := h.gathered
  simp [pieces,valid]
  exact a



theorem compiled (kind : k ∈ [.CaseClause,.DefaultClause,.CaseClauses,.SwitchStatement])
    (valid : accepted r opts cfg (.production k ts ρ xs) = .ok ())
    (input : Inputs r opts cfg path k xs tail 0 xs ps)
    (shape : (∃ w more, ps = .word w :: more) ∨ (∃ cs more, ps = .cases cs :: more)) :
    compile r opts (.production k ts ρ xs) path cfg tail = switchPart (web r cfg) k ps := by
  unfold accepted at valid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces r opts _ xs path cfg tail
      rw [input.compiled rfl]
    rcases shape with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> rfl


theorem caseCompiled (yes : Blocks.Authorized r cfg (.production .CaseBlock ts ρ xs))
    (input : Inputs r opts cfg path .CaseBlock xs tail 0 xs ps) :
    compile r opts (.production .CaseBlock ts ρ xs) path cfg tail =
      switchPart (web r cfg) .CaseBlock ps := by
  have pass : LegacyFunctions.validBlock (.production .CaseBlock ts ρ xs) (web r cfg) = .ok true := yes.runtime
  have valid : accepted r opts cfg (.production .CaseBlock ts ρ xs) = .ok () := by
    exact yes.accepted_node (.inr rfl)
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts _ xs path cfg tail
    rw [input.compiled rfl]
  change checkBlockNode (.production .CaseBlock ts ρ xs) (web r cfg)
    (switchPart (web r cfg) .CaseBlock ps) = _
  unfold checkBlockNode
  rw [pass]

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
