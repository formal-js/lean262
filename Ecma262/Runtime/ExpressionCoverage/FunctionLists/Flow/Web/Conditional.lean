module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Web.Arm

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StatementAudit.Conditional (one two)
open Iteration (after)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {ctx : Context} {root x y : Node} {ts us vs ws a b kw lp rp sep it br dk semi : Grammar.Stream}
  {ρ σ τ υ α β φ κ : Env} {xs ys zs ls rs : List Node} {path : List Nat} {tail allow inner : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT} {test : Syntax.Expr}

namespace Web
open StatementAudit.Conditional (contribution Permitted)

variable {z : Node}
private theorem compiled {ps : List Piece}
    (valid : accepted r opts cfg (.production .IfStatement ts ρ xs) = .ok ())
    (parts : pieces r opts .IfStatement xs path cfg tail = .ok (.word w :: ps)) :
    compile r opts (.production .IfStatement ts ρ xs) path cfg tail =
      ScriptSyntax.production r cfg opts .IfStatement (.word w :: ps) := by
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts _ xs path cfg tail
    rw [parts]
  rfl

private theorem guard
    (good : compile ctx.realm ctx.opts (.production .Expression us σ ys) path ctx.cfg false = .ok (.expr test)) :
    piece ctx (.production .Expression us σ ys) path false = .ok (.expr test) := by
  rw [piece,good]; rfl

theorem single (ok : accepted ctx.realm ctx.opts ctx.cfg (.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp x)) = .ok ())
    (sc : scopes (.production .Statement vs τ [.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp x)]) = only (contribution x))
    (good : compile ctx.realm ctx.opts (.production .Expression us σ ys) (2::0::path) ctx.cfg false = .ok (.expr test))
    (left : Ready ctx allow x (4::0::path) (tail && (x.symbol == some .Statement))) :
    Branch ctx allow (.production .Statement vs τ [.production .IfStatement ts ρ
      (one kw lp (.production .Expression us σ ys) rp x)]) path tail := by
  obtain ⟨p,arm⟩ := left
  obtain ⟨ds,eq,ns⟩ := arm.source
  let children := one kw lp (.production .Expression us σ ys) rp x
  have parts : pieces ctx.realm ctx.opts .IfStatement children (0::path) ctx.cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body p] := by
    have no : Tail.child .IfStatement children 2 = false := rfl
    have next : Tail.child .IfStatement children 4 = (x.symbol == some .Statement) := rfl
    have a := arm.run
    have g := guard (ctx := ctx) good
    unfold piece compile at a g
    simp only [Bool.and_comm tail] at a
    unfold children one at no next ⊢
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,beq_self_eq_true,ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.reduceAdd,no,next,Bool.and_false,Bool.false_and,g,a]
    rfl
  refine ⟨p.nested (.ifThen test.code p.code),Jumps.wrap ?_,
    ⟨ds,?_,ns⟩,rfl,rfl,rfl,arm.vars,arm.clear⟩
  · rw [compiled ok parts]; rfl
  · rw [sc,eq];rfl

theorem assemble (ok : accepted ctx.realm ctx.opts ctx.cfg (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)) = .ok ())
    (sc : scopes (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)]) =
        only (both (contribution x) (contribution y)))
    (good : compile ctx.realm ctx.opts (.production .Expression us σ ys) (2::0::path) ctx.cfg false = .ok (.expr test))
    (l : Arm ctx allow x (4::0::path) (tail && (x.symbol == some .Statement)) p)
    (r : Arm ctx allow y (6::0::path) (tail && (y.symbol == some .Statement)) q) :
    let out := (ScriptBody.list [p,q]).nested (.ifElse test.code p.code q.code)
    let stmt : Node := (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)])
    compile ctx.realm ctx.opts stmt path ctx.cfg tail = .ok (.body out) ∧ Exports allow stmt out := by
  obtain ⟨ds,eq,ns⟩ := l.source
  obtain ⟨es,eq',ns'⟩ := r.source
  let children := two kw lp (.production .Expression us σ ys) rp x sep y
  have parts : pieces ctx.realm ctx.opts .IfStatement children (0::path) ctx.cfg tail =
      .ok [.word (Node.terminal kw).text,.word (Node.terminal lp).text,
        .expr test,.word (Node.terminal rp).text,.body p,
        .word (Node.terminal sep).text,.body q] := by
    have no : Tail.child .IfStatement children 2 = false := rfl
    have first : Tail.child .IfStatement children 4 = (x.symbol == some .Statement) := rfl
    have last : Tail.child .IfStatement children 6 = (y.symbol == some .Statement) := rfl
    have a := l.run
    have b := r.run
    have g := guard (ctx := ctx) good
    unfold piece compile at a b g
    simp only [Bool.and_comm tail] at a b
    unfold children two at no first last ⊢
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,beq_self_eq_true,ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Nat.reduceAdd,no,first,last,Bool.and_false,Bool.false_and,g,a,b]
    rfl
  refine ⟨Jumps.wrap ?_,
    ⟨ds++es,?_,?_⟩,rfl,rfl,rfl,?_,?_⟩
  · rw [compiled ok parts]; rfl
  · rw [sc,eq,eq'];rfl
  · simpa [ScriptBody.list,ScriptBody.nested] using StatementAudit.names_append ns ns'
  · have a := l.vars
    have b := r.vars
    unfold blockVars at *
    simp only [ScriptBody.list,ScriptBody.nested,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.filter_append,a,b]
  · intro off
    obtain ⟨lb,lc⟩ := l.clear off
    obtain ⟨rb,rc⟩ := r.clear off
    simp [ScriptBody.list,ScriptBody.nested,lb,lc,rb,rc]

theorem double (ok : accepted ctx.realm ctx.opts ctx.cfg (.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)) = .ok ())
    (sc : scopes (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)]) =
        only (both (contribution x) (contribution y)))
    (good : compile ctx.realm ctx.opts (.production .Expression us σ ys) (2::0::path) ctx.cfg false = .ok (.expr test))
    (left : Ready ctx allow x (4::0::path) (tail && (x.symbol == some .Statement)))
    (right : Ready ctx allow y (6::0::path) (tail && (y.symbol == some .Statement))) :
    Branch ctx allow (.production .Statement vs τ [.production .IfStatement ts ρ
      (two kw lp (.production .Expression us σ ys) rp x sep y)]) path tail := by
  obtain ⟨p,l⟩ := left
  obtain ⟨q,r⟩ := right
  exact ⟨_,assemble ok sc good l r⟩

def Functions (ctx : Context) (root : Node) (offer : Node → Bool) :=
  ∀ {ts ρ xs}, Within root (.production .FunctionDeclaration ts ρ xs) →
    Valid ctx (.production .FunctionDeclaration ts ρ xs) →
    offer (.production .FunctionDeclaration ts ρ xs) = true → Permitted ctx.cfg →
      ∀ allow path tail, Ready ctx allow (.production .FunctionDeclaration ts ρ xs)
        path (tail && ((Node.production .FunctionDeclaration ts ρ xs).symbol == some .Statement))

theorem ordinary (run : Branch ctx allow (.production .Statement ts ρ xs) path tail) :
    Ready ctx allow (.production .Statement ts ρ xs) path
      (tail && ((Node.production .Statement ts ρ xs).symbol == some .Statement)) := by
  cases tail <;> exact standard run

end Web
end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
