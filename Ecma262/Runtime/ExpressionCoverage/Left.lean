module

public import Ecma262.Runtime.ExpressionCoverage.LeftChain

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Left
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts us w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool}

open SyntaxCoverage (dispatch)

inductive Parts : List Piece → Prop where
  | one : Parts [.expr e]
  | new : Parts [.word sym,.expr e]
  | chain : Parts [.expr e,.part (.chain first rest priv)]

theorem compile_expr (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ kinds)
    (seq : pieces ctx.realm ctx.opts k xs path ctx.cfg tail = .ok parts) (form : Parts parts) :
    compile ctx.realm ctx.opts (.production k ts ρ xs) path ctx.cfg tail =
      dispatch ctx.realm ctx.cfg ctx.opts tail k parts := by
  have valid := local_valid p (List.mem_append_left _ m)
  unfold Context.web at valid
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces ctx.realm ctx.opts _ xs path ctx.cfg tail
      rw [seq]
    cases form <;> rfl

theorem direct (p : Input ctx k (.production k ts ρ xs)) (m : k ∈ kinds)
    (children : Ready ctx (.production k ts ρ xs)) (member : x ∈ xs)
    (sub : Retained ctx.grammar j x) (arg : j ∈ childKinds) : Typed ctx x :=
  children.direct _ member _ arg (inputChild p (List.mem_append_left _ m) member sub)

theorem pass (p : Input ctx k (.production k ts ρ [x]))
    (m : k ∈ [.LeftHandSideExpression,.NewExpression])
    (sub : Typed ctx x) : Typed ctx (.production k ts ρ [x]) := by
  intro path tail
  obtain ⟨e,done,data⟩ := sub (0::path) (Tail.child k [x] 0 && tail)
  have seq : pieces ctx.realm ctx.opts k [x] path ctx.cfg tail = .ok [.expr e] := by
    unfold compile at done
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,done]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  all_goals
    refine ⟨_,?_,data.chain rfl (by decide)⟩
    rw [compile_expr p (by decide) seq .one]
    rfl

theorem construct (p : Input ctx .NewExpression (.production .NewExpression ts ρ [.terminal w,x]))
    (text : spelling w = [110,101,119]) (sub : Typed ctx x) :
    Typed ctx (.production .NewExpression ts ρ [.terminal w,x]) := by
  intro path tail
  obtain ⟨e,done,_⟩ := sub (1::path) (Tail.child .NewExpression [.terminal w,x] 1 && tail)
  have seq : pieces ctx.realm ctx.opts .NewExpression [.terminal w,x] path ctx.cfg tail =
      .ok [.word (spelling w),.expr e] := by
    unfold compile at done
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,done]
    rfl
  rw [text] at seq
  refine ⟨{code := .newBare e.code},?_,⟨rfl,rfl,rfl⟩⟩
  rw [compile_expr p (by decide) seq .new]
  rfl

theorem optional (p : Input ctx .OptionalExpression (.production .OptionalExpression ts ρ [x,y]))
    (sub : Typed ctx x) (steps : Input ctx .OptionalChain y) (ready : ChainReady ctx y) :
    Typed ctx (.production .OptionalExpression ts ρ [x,y]) := by
  intro path tail
  obtain ⟨e,done,_⟩ := sub (0::path) (Tail.child .OptionalExpression [x,y] 0 && tail)
  obtain ⟨first,rest,run⟩ := chain steps ready (1::path) (Tail.child .OptionalExpression [x,y] 1 && tail)
  let priv := (ExpressionErrors.shape ctx.cfg.strict false y).restrictedDelete
  have seq : pieces ctx.realm ctx.opts .OptionalExpression [x,y] path ctx.cfg tail =
      .ok [.expr e,.part (.chain first rest priv)] := by
    unfold compile at done run
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      done,run]
    rfl
  refine ⟨{code := .optionalChain e.code first rest,privateRef := priv},?_,⟨rfl,?_,rfl⟩⟩
  · rw [compile_expr p (by decide) seq .chain]
    rfl
  · change (priv || false || false) = priv
    simp

theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨row,mem,h⟩ := grammar p (List.mem_append_left _ m)
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · change row ∈ [_,_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    all_goals
      cases h with
      | call sub last =>
        cases last
        exact pass p (by decide) (direct p (by decide) children (by simp) sub (by decide))
  · change row ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases h with
      | call sub last =>
        cases last
        exact pass p (by decide) (direct p (by decide) children (by simp) sub (by decide))
    · cases h with
      | word text next =>
        cases next with
        | call sub last =>
          cases last
          exact construct p text (direct p (by decide) children (by simp) sub (by decide))
  · change row ∈ [_,_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    all_goals
      cases h with
      | call sub next =>
        cases next with
        | call steps last =>
          cases last
          have input := inputChild p (by decide) (by simp) steps
          exact optional p (direct p (by decide) children (by simp) sub (by decide)) input
            (children.chains _ (by simp [Node.children]) input)

end Ecma262.Runtime.ExpressionCoverage.Left
