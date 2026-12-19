module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Named
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Annex
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic.Header
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Header
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks.Compiler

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


open Jumps (Safe)

/-- Descend through statement and block boundaries, preserving the
nearest iteration target. Expressions and nested functions are separate
obligations under the expression induction. -/
def treeUsing (offer : Node → Bool) (extensions : Bool) (inside : Bool) : Node → Bool
  | .production .StatementList _ _ [last@(.production .StatementListItem ..)] => treeUsing offer extensions inside last
  | .production .StatementList _ _ [prior@(.production .StatementList ..),
      last@(.production .StatementListItem ..)] => treeUsing offer extensions inside prior && treeUsing offer extensions inside last
  | x@(.production .StatementListItem _ _ [stmt@(.production .Statement ..)]) => treeUsing offer extensions inside stmt || offer x
  | x@(.production .StatementListItem _ _ [.production .Declaration ..]) => StaticSeries.Resources.declaration x || offer x
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,.terminal _]]] => true
  | .production .Statement _ _ [.production .BlockStatement _ _
      [blk@(.production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _])]] =>
    (Blocks.distinct blk || extensions) && treeUsing offer extensions inside list
  | .production .Statement _ _ [.production .VariableStatement ..] => true
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..)]] =>
    treeUsing offer extensions inside l
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,l@(.production .Statement ..),
        .terminal _,r@(.production .Statement ..)]] =>
    treeUsing offer extensions inside l && treeUsing offer extensions inside r
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,fn@(.production .FunctionDeclaration ..)]] =>
    extensions && offer fn
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,fn@(.production .FunctionDeclaration ..),
        .terminal _,stmt@(.production .Statement ..)]] =>
    extensions && offer fn && treeUsing offer extensions inside stmt
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,stmt@(.production .Statement ..),
        .terminal _,fn@(.production .FunctionDeclaration ..)]] =>
    extensions && offer fn && treeUsing offer extensions inside stmt
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,f@(.production .FunctionDeclaration ..),
        .terminal _,g@(.production .FunctionDeclaration ..)]] =>
    extensions && offer f && offer g
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .WhileStatement _ _ [.terminal _,.terminal _,.production .Expression ..,
        .terminal _,s@(.production .Statement ..)]]]] => treeUsing offer extensions true s
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .DoWhileStatement _ _ [.terminal _,s@(.production .Statement ..),.terminal _,
        .terminal _,.production .Expression ..,.terminal _,.terminal _]]]] => treeUsing offer extensions true s
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .ForStatement ts ρ xs]]] =>
    Classic.header ts ρ xs && xs.attach.all fun y => y.val.symbol != some .Statement || treeUsing offer extensions true y.val
  | .production .Statement _ _ [.production .BreakableStatement _ _ [.production .IterationStatement _ _
      [.production .ForInOfStatement ts ρ xs]]] =>
    (ForInOf.header ts ρ xs || (extensions && ForInOf.Annex.header ts ρ xs)) &&
      xs.attach.all fun y => y.val.symbol != some .Statement || treeUsing offer extensions true y.val ||
        (extensions && ForInOf.Annex.header ts ρ xs && offer y.val)
  | x@(.production .Statement _ _ [.production .TryStatement ..]) =>
    (if extensions then Exceptions.Annex.testWith true x else Exceptions.testWith false x) &&
      (Exceptions.lists x).attach.all fun y => treeUsing offer extensions inside y.val
  | .production .Statement _ _ [.production .WithStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,s@(.production .Statement ..)]] =>
    extensions && treeUsing offer extensions inside s
  | x@(.production .Statement _ _ [.production .BreakableStatement _ _ [.production .SwitchStatement ..]]) =>
    SwitchNested.test offer extensions x && (SwitchNested.branches offer extensions x).attach.all fun y => treeUsing offer extensions inside y.val
  | .production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal sep,.production .LabelledItem _ _
        [stmt@(.production .Statement ..)]]] =>
    extensions && spelling sep == [58] && treeUsing offer extensions inside stmt
  | .production .Statement _ _ [.production k _ _
      [.terminal _,.production .LabelIdentifier ..,.terminal _]] =>
    extensions && (k == .BreakStatement || k == .ContinueStatement)
  | x@(.production .Statement ..) => Jumps.arm inside x
  | _ => false
termination_by x => sizeOf x
decreasing_by
  all_goals
    subst_vars
    first
    | exact (Exceptions.below y.property).smaller
    | exact (SwitchNested.below y.property).smaller
    | try have h := List.sizeOf_lt_of_mem y.property
      simp
      omega

def treeWith := treeUsing (fun _ => false)

def tree := treeWith false

def item : Node → Bool
  | x@(.production .StatementListItem ..) => tree false x
  | _ => false

theorem notLabelled {offer : Node → Bool} {ext : Bool} (yes : treeUsing offer ext allow x = true) : isLabelledFunction x = false := by
  fun_induction treeUsing offer ext allow x <;> try first | contradiction | rfl
  · rename_i ih
    exact Named.noFunction (ih (Bool.and_eq_true_iff.mp yes).2)
  · obtain ⟨_,kind⟩ := Bool.and_eq_true_iff.mp yes
    simp only [Bool.or_eq_true,beq_iff_eq] at kind
    rcases kind with rfl|rfl <;> rfl
  · exact (Jumps.arm_of_test yes).notLabelled

theorem safe (yes : tree allow x = true) : Safe allow x := by
  unfold tree treeWith at yes
  fun_induction treeUsing (fun _ => false) false allow x
  · rename_i ih
    intro q l h
    change (Labels.inspect q _ l || false) = false
    rw [ih (by simpa using yes) _ _ h]; rfl
  · rename_i ih jh
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    intro q l h
    let clear := Labels.clearPending q l
    change (Labels.inspect q _ clear || (Labels.inspect q _ clear || false)) = false
    have next := Ecma262.Grammar.Labels.clearPending_inIteration q h
    rw [ih left _ _ next,jh right _ _ next]; rfl
  · rename_i ih
    intro q l h
    change (Labels.inspect q _ l || false) = false
    rw [ih (by simpa using yes) _ _ h]; rfl
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · rename_i ih
    intro q l h
    let clear := Labels.clearPending q l
    have next := Ecma262.Grammar.Labels.clearPending_inIteration q h
    change ((((false || (Labels.inspect q _ clear || (false || false))) || false) || false)) = false
    rw [ih (Bool.and_eq_true_iff.mp yes).2 _ _ next]; rfl
  · intro _ _ _; rfl
  · rename_i ih
    exact Jumps.one_closed (notLabelled yes) (ih yes)
  · rename_i ih jh
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp yes
    exact Jumps.two_closed (notLabelled left) (notLabelled right) (ih left) (jh right)
  · simp at yes
  · simp at yes
  · simp at yes
  · simp at yes
  · rename_i ih
    exact fun q l _ => Jumps.loop_closed (Jumps.pre_closed (notLabelled yes) (ih yes)) q l
  · rename_i ih
    exact fun q l _ => Jumps.loop_closed (Jumps.post_closed (notLabelled yes) (ih yes)) q l
  · rename_i ih
    obtain ⟨guard,children⟩ := Bool.and_eq_true_iff.mp yes
    refine fun q l _ => Jumps.loop_closed (Classic.safe guard ?_) q l
    intro t e cs mem
    have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
    exact ih ⟨_,mem⟩ hit
  · rename_i ih
    obtain ⟨guard,children⟩ := Bool.and_eq_true_iff.mp yes
    simp only [Bool.false_and,Bool.or_false] at guard
    refine fun q l _ => Jumps.loop_closed (ForInOf.safe guard ?_) q l
    intro t e cs mem
    have hit := List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..)
    exact ih ⟨_,mem⟩ ((Bool.or_eq_true_iff.mp hit).resolve_right (by simp))
  · rename_i ih
    obtain ⟨guard,children⟩ := Bool.and_eq_true_iff.mp yes
    refine Exceptions.safe guard fun y mem => ?_
    exact ih ⟨_,mem⟩ (List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..))
  · simp at yes
  · rename_i ih
    obtain ⟨guard,children⟩ := Bool.and_eq_true_iff.mp yes
    refine SwitchNested.safe guard fun y mem => ?_
    exact ih ⟨_,mem⟩ (List.all_eq_true.mp children ⟨_,mem⟩ (List.mem_attach ..))
  · simp at yes
  · simp at yes
  · exact (Jumps.arm_of_test yes).closed
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow
