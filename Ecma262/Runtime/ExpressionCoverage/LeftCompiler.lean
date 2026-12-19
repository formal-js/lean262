module

public import Ecma262.Runtime.ExpressionCoverage.LeftGrammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Left
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts us w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool}

open SyntaxCoverage (dispatch)

inductive Inputs (ctx : Context) (path : List Nat) : Nat → List Node → List Piece → Prop where
  | done : Inputs ctx path i [] []
  | word {t : Stream} {ys : List Node} (text : spelling t = codes) (more : Inputs ctx path (i+1) ys ps) :
      Inputs ctx path i (.terminal t :: ys) (.word codes :: ps)
  | call {node : Node} {ys : List Node} (code : compile ctx.realm ctx.opts node (i::path) ctx.cfg false = .ok p)
      (more : Inputs ctx path (i+1) ys ps) : Inputs ctx path i (node::ys) (p::ps)

private def gather (ctx : Context) (path : List Nat) (i : Nat) (xs : List Node) :=
  ((Node.foldChildren (compileNode ctx.realm ctx.opts) xs).zipIdx i).mapM fun (f,j) =>
    f (j::path) ctx.cfg false

private theorem Inputs.gathered (h : Inputs ctx path i xs ps) :
    gather ctx path i xs = .ok ps := by
  induction h with
  | done => rfl
  | word text _ ih =>
    subst_vars
    unfold gather at *
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [ih]
    rfl
  | call code _ ih =>
    unfold gather at *
    unfold compile at code
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [ih,code]
    rfl

/-- The only call in tail position in a chain is the final step.
The compiler applies this flag when appending that step. -/
theorem Inputs.compiled (h : Inputs ctx path 0 xs ps) (tail : Bool) :
    pieces ctx.realm ctx.opts .OptionalChain xs path ctx.cfg tail = .ok ps := by
  have off (i : Nat) : Tail.child .OptionalChain xs i = false := by
    simp [Tail.child]
    split <;> rfl
  simp [pieces,off]
  exact h.gathered

inductive Lead : Piece → Prop where
  | start : Lead (.word [63,46])
  | more : Lead (.part (.chain first rest priv))

theorem assembly (input : Input ctx .OptionalChain (.production .OptionalChain ts ρ xs))
    (h : Inputs ctx path 0 xs (a :: ps)) (lead : Lead a) (tail : Bool) :
    compile ctx.realm ctx.opts (.production .OptionalChain ts ρ xs) path ctx.cfg tail =
      dispatch ctx.realm ctx.cfg ctx.opts tail .OptionalChain (a :: ps) := by
  have valid := local_valid input (by decide)
  unfold Context.web at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces ctx.realm ctx.opts .OptionalChain xs path ctx.cfg tail
    rw [h.compiled tail]
  cases lead <;> rfl

def ChainCode (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ first rest, compile ctx.realm ctx.opts x path ctx.cfg tail =
    .ok (.part (.chain first rest (ExpressionErrors.shape ctx.cfg.strict false x).restrictedDelete))

/-- Matching the real set of step forms also records whether the
final member is private. A previous private access alone is irrelevant. -/
inductive Last : List Piece → Bool → Prop where
  | args : Last [.part (.arguments items)] false
  | computed : Last [.word [91],.expr e,.word [93]] false
  | publicStart : Last [.part (Syntax.publicName units)] false
  | publicMore : Last [.word [46],.part (Syntax.publicName units)] false
  | privateStart : Last [.part (.name name true)] true
  | privateMore : Last [.word [46],.part (.name name true)] true

theorem appendStep (lead : Lead a) (last : Last ps priv) (tail : Bool) (ctx : Context) :
    ∃ first rest, dispatch ctx.realm ctx.cfg ctx.opts tail .OptionalChain (a :: ps) =
      .ok (.part (.chain first rest priv)) := by
  cases lead <;> cases last
  all_goals try unfold Syntax.publicName; split
  all_goals exact ⟨_,_,rfl⟩

theorem assemble (input : Input ctx .OptionalChain (.production .OptionalChain ts ρ xs))
    (h : Inputs ctx path 0 xs (a :: ps)) (lead : Lead a) (last : Last ps priv)
    (eq : (ExpressionErrors.shape ctx.cfg.strict false (.production .OptionalChain ts ρ xs)).restrictedDelete =
      priv) (tail : Bool) : ChainCode ctx (.production .OptionalChain ts ρ xs) path tail := by
  unfold ChainCode
  rw [assembly input h lead tail,eq]
  exact appendStep lead last tail ctx

end Ecma262.Runtime.ExpressionCoverage.Left
