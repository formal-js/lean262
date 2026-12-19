module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Assemble
public import Ecma262.Runtime.StatementAudit.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar ScriptSyntax LoopAudit Declarations FunctionBody
open StatementAudit (Matches names_append lexical variables)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {test : Node → Bool} {root x y : Node}
  {ts us : Grammar.Stream} {ρ σ : Env} {path : List Nat} {tail : Bool}
  {ps : List ScriptBody} {p : ScriptBody}

/-- Each item must account for its own top-level declarations. There is
no restriction on the number of declarations per item, nor on the order
in which they and the executable statements occur. -/
def Item (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) : Prop :=
  ∃ p : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧
    Matches x [p] ∧ p.freeBreak = false ∧ p.freeContinue = false

def Supplied (ctx : Context) (test : Node → Bool) (root : Node) : Prop :=
  ∀ x, Within root x → Valid ctx x → test x = true →
    (∃ ts ρ xs, x = .production .StatementListItem ts ρ xs) ∧
    ∀ path tail, Item ctx x path tail

def items (test : Node → Bool) : Node → Bool
  | .production .StatementList _ _ [last] => test last
  | .production .StatementList _ _ [prior,last] => items test prior && test last
  | _ => false
termination_by x => sizeOf x
decreasing_by simp; omega

structure Result (ctx : Context) (x : Node) (path : List Nat) (tail : Bool)
    (ps : List ScriptBody) : Prop where
  shape : ∃ span env cs, x = .production .StatementList span env cs
  run : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.items ps)
  matched : Matches x ps
  noBreak : ps.any ScriptBody.freeBreak = false
  noContinue : ps.any ScriptBody.freeContinue = false

private theorem append (prior : Result ctx x (0::path)
    (Tail.child .StatementList [x,y] 0 && tail) ps)
    (shape : ∃ t r xs, y = .production .StatementListItem t r xs)
    (last : Item ctx y (1::path) (Tail.child .StatementList [x,y] 1 && tail)) :
    ∃ parts, Result ctx (.production .StatementList ts ρ [x,y]) path tail parts := by
  obtain ⟨p,run,right,brk,cont⟩ := last
  refine ⟨ps ++ [p],⟨_,_,_,rfl⟩,Series.more (ctx := ctx) prior.run run,?_,?_,?_⟩
  · obtain ⟨_,_,_,rfl⟩ := prior.shape
    obtain ⟨_,_,_,rfl⟩ := shape
    obtain ⟨l,el,ll,vl⟩ := prior.matched
    obtain ⟨d,ed,ld,vd⟩ := right
    refine ⟨l.append d,?_,?_,?_⟩
    · change (do return (← scopes _).append (← scopes _) : Declarations.Result) = _
      rw [el,ed]; rfl
    · simpa only [Scopes.append,Scope.append,StatementAudit.lexical,List.flatMap_append,List.map_append]
        using names_append ll ld
    · simpa only [Scopes.append,Scope.append,StatementAudit.variables,List.flatMap_append] using names_append vl vd
  · simp [prior.noBreak,brk]
  · simp [prior.noContinue,cont]

private theorem child_valid {xs : List Node}
    (ok : Valid ctx (.production .StatementList ts ρ xs)) (mem : y ∈ xs) : Valid ctx y := by
  apply ok.child mem
  intro rest; cases ctx.cfg.strict <;> cases y <;> rfl

theorem compile_list (supply : Supplied ctx test root) (yes : items test x = true)
    (loc : Within root x) (valid : Valid ctx x) (path : List Nat) (tail : Bool) :
    ∃ ps, Result ctx x path tail ps := by
  fun_induction items test x generalizing path tail
  · obtain ⟨⟨_,_,_,rfl⟩,use⟩ :=
      supply _ (loc.child (.head _)).position (child_valid valid (.head _)) yes
    obtain ⟨p,run,matched,brk,cont⟩ := use (0::path)
      (Tail.child .StatementList _ 0 && tail)
    refine ⟨[p],⟨_,_,_,rfl⟩,pass .list ?_,matched,by simp [brk],by simp [cont]⟩
    exact run
  · rename_i ih
    obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨shape,use⟩ := supply _ (loc.child (.tail _ (.head _))).position
      (child_valid valid (.tail _ (.head _))) last
    exact (ih prior (loc.child (.head _)).position (child_valid valid (.head _))
      (0::path) (Tail.child .StatementList _ 0 && tail)).elim fun _ done =>
        append done shape (use _ _)
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
