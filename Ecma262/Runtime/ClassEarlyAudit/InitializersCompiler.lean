module

public import Ecma262.Runtime.ClassEarlyAudit.InitializersEffects
public import Ecma262.Runtime.ExpressionCoverage.Yield
public import Ecma262.Runtime.ExpressionCoverage.UnaryCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ClassEarlyAudit.Initializers
open Runner
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h live final : Heap} {fn recv : ObjectId}

open Grammar ScriptSyntax LoopAudit ExpressionCoverage
open JSON.LiteralEvaluation (operand)

variable {ctx : Context} {ts w : Stream} {ρ : Env} {x : Node}
    {path : List Nat} {tail : Bool} {e : Syntax.Expr}

inductive Kind where
  | yield | wait
  deriving DecidableEq

theorem waitTerm
    (valid : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
      (.production .AwaitExpression ts ρ [.terminal w,x]) = true)
    (word : spelling w = [97,119,97,105,116])
    (child : compile ctx.realm ctx.opts x (1::path) ctx.cfg false = .ok (.expr e)) :
    compile ctx.realm ctx.opts (.production .AwaitExpression ts ρ [.terminal w,x])
      path ctx.cfg tail =
      .ok (.expr (Unary.valueExpr (.await e.code))) := by
  have seq : pieces ctx.realm ctx.opts .AwaitExpression [.terminal w,x] path ctx.cfg tail =
      .ok [.word (spelling w),.expr e] := by
    unfold compile at child
    have no : (Tail.child .AwaitExpression [.terminal w,x] 1 && tail) = false := by cases tail <;> rfl
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,no,child]
    rfl
  rw [Unary.compile_expr (by decide) valid seq .pre,word,Unary.await_dispatch]

/-- The compiled expression evaluates a blocked program, with no NamedEvaluation. -/
def Stops (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ p e, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr e) ∧ e.named ctx.realm = none ∧
    e.eval ctx.realm = JSON.LiteralEvaluation.operand p ∧ Blocked p

/-- Recognize a *direct* Await or nondelegating Yield, looking through
the actual single-child expression productions. Arbitrary expressions
merely containing either production need not suspend. Failure carries no
negative information. The operand itself can evaluate arbitrary code. -/
def directTerm (ctx : Context) (kind : Kind) :
    Nat → (x : Node) → (path : List Nat) → (tail : Bool) →
      Option (PLift (Stops ctx x path tail))
  | 0, _, _, _ => none
  | n+1,.production .Initializer _ _ [.terminal _,x],path,_ => do
    let child ← directTerm ctx kind n x (1::path) false
    return ⟨by
      obtain ⟨p,e,compiled,unnamed,same,no⟩ := child.down
      exact ⟨p,e,Yield.init compiled,unnamed,same,no⟩⟩
  | _+1,.production .YieldExpression _ _ [.terminal _],path,tail =>
    if kind = .yield then
      some ⟨⟨_,_,Yield.bare ctx path tail,rfl,rfl,blocked_yield ctx.realm none⟩⟩
    else none
  | _+1,.production .YieldExpression _ _ [.terminal _,x],path,_ =>
    if kind = .yield then
      match child : compile ctx.realm ctx.opts x (1::path) ctx.cfg false with
      | .ok (.expr e) =>
        some ⟨⟨_,_,Yield.direct child,rfl,rfl,blocked_yield ctx.realm (some (e.eval ctx.realm))⟩⟩
      | _ => none
    else none
  | _+1,.production .AwaitExpression ts ρ [.terminal w,x],path,_ =>
    if valid : kind = .wait ∧ validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal ctx.web
        (.production .AwaitExpression ts ρ [.terminal w,x]) = true ∧
        spelling w = [97,119,97,105,116] then
      match child : compile ctx.realm ctx.opts x (1::path) ctx.cfg false with
      | .ok (.expr e) =>
        some ⟨⟨_,_,waitTerm valid.2.1 valid.2.2 child,rfl,rfl,blocked_await ctx.realm (e.eval ctx.realm)⟩⟩
      | _ => none
    else none
  | n+1,.production k _ _ [x],path,tail => do
    if m : k ∈ LogicalAudit.chainLevels then
      let child ← directTerm ctx kind n x (0::path) (tail && k != .CoalesceExpressionHead)
      return ⟨by
        obtain ⟨p,e,compiled,unnamed,same,no⟩ := child.down
        exact ⟨p,e,LogicalAudit.compile_chain m compiled,unnamed,same,no⟩⟩
    else none
  | _+1,_,_,_ => none

theorem no_normal_invocation {cell : Cell} {body : Program Value}
    (stored : live.objects fn = some cell)
    (selected : δ.body live.contexts fn cell (.call (.object recv) []) = some body)
    (no : Blocked body) (v : Value) :
    ¬ Runs δ live (invoke fn (.call (.object recv) [])) final (.ok v) := by
  rw [Conventions.method_iff]
  rintro ⟨_,_,found,chosen,run⟩
  rw [stored] at found
  cases found
  rw [selected] at chosen
  cases chosen
  exact no run

/-- Independent of the particular fresh locations chosen by the runner,
the selected call body cannot return a language value without suspension.
Use the actual compiler and both stored syntax nodes for this check. -/
def checkBlocked {initial : Realm} {host : Host} {cell : Cell}
    {slots : FunctionSlots} {field : Key ⊕ PrivateName} {body : Program Value}
    (flavor : cell.flavor = .function slots) (key : slots.fieldInitializerName = some field)
    (selected : (dispatch initial host).body live.contexts fn cell (.call (.object recv) []) =
      some body)
    (kind : Kind) (fuel : Nat) : Option (PLift (Blocked body)) := do
  match home : cell.realm with
  | none => none
  | some r =>
    if ok : slots.classConstructor = false ∧ runtimeCoversReady slots.code = true then
      match header : translateBody r (slots.config r) {} slots.params (0::slots.site.path) with
      | .ok (.params ps) =>
        let term ← directTerm ⟨r,{},{},slots.config r⟩ kind fuel slots.code (1::slots.site.path)
          (Tail.functionRoot (slots.config r).strict slots.code)
        return ⟨by
          obtain ⟨p,e,compiled,unnamed,same,no⟩ := term.down
          have rhs : translateBody r (slots.config r) {} slots.code (1::slots.site.path) =
              .ok (.expr e) := by
            simp only [translateBody,ok.2,Bool.not_true,Bool.false_eq_true,ite_false]
            exact compiled
          have code := ClassAudit.compile_initializer key header rhs
          simp only [dispatch,ecmaDispatch,flavor,functionBody,home,code,Except.toOption,
            Option.bind,Bind.bind,pure,Option.some.injEq] at selected
          cases selected
          exact @fieldCall fn r slots ps field key ok.1 e unnamed p same (@no) (.object recv) []⟩
      | _ => none
    else none

end Ecma262.Runtime.ClassEarlyAudit.Initializers
