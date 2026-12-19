module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Annex.Checks
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Syntax

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
variable {offer : Node → Bool} {ext : Bool}

variable {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p q : ScriptBody}
  {k j : NT}

/-- Open statements still require the ordinary induction with exactly
the iteration context that was active before entering the switch. -/

structure Query where
  good : Bool
  todo : List Node

def Query.given (x : Node) : Query := ⟨!isLabelledFunction x,[x]⟩
def Query.done : Query := ⟨true,[]⟩
def Query.check (b : Bool) : Query := ⟨b,[]⟩
def Query.pair (u v : Query) : Query := ⟨u.good && v.good,u.todo ++ v.todo⟩
def Query.all (qs : List Query) : Query := ⟨qs.all Query.good, qs.flatMap Query.todo⟩

def acceptedCatch (ext : Bool) (x : Node) : Bool :=
  Exceptions.catchTest ext x || (ext && Exceptions.Annex.simple ext x)

def attempt (ext : Bool) : Node → Bool
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c@(.production .Catch ..)]] =>
    Exceptions.blockTest ext body && acceptedCatch ext c
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,f@(.production .Finally ..)]] =>
    Exceptions.blockTest ext body && Exceptions.finallyTest ext f
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c,f]] =>
    Exceptions.blockTest ext body && acceptedCatch ext c && Exceptions.finallyTest ext f
  | _ => false

theorem ordinary (yes : attempt false x = true) : Exceptions.testWith false x = true := by
  unfold attempt at yes
  split at yes <;> first | contradiction | simpa [acceptedCatch,Exceptions.testWith] using yes

/-- Walk through protected regions and lexical scopes without treating
them as new jump targets. Only the source-checked path can admit an
Annex B catch or a with-statement. -/
def expand (offer : Node → Bool) (ext : Bool) : Node → Query
  | .production .StatementList _ _ [last@(.production .StatementListItem ..)] => expand offer ext last
  | .production .StatementList _ _ [left@(.production .StatementList ..),
      right@(.production .StatementListItem ..)] => (expand offer ext left).pair (expand offer ext right)
  | x@(.production .StatementListItem _ _ [s@(.production .Statement ..)]) =>
    if offer x then .done else expand offer ext s
  | x@(.production .StatementListItem _ _ [.production .Declaration ..]) =>
    .check (StaticSeries.Resources.declaration x || offer x)
  | .production .Statement _ _ [.production .BlockStatement _ _
      [.production .Block _ _ [.terminal _,.terminal _]]] => .done
  | .production .Statement _ _ [.production .BlockStatement _ _
      [b@(.production .Block _ _ [.terminal _,ls@(.production .StatementList ..),.terminal _])]] =>
    (Query.check (Blocks.distinct b || ext)).pair (expand offer ext ls)
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,left@(.production .Statement ..)]] =>
    expand offer ext left
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,left@(.production .Statement ..),
        .terminal _,right@(.production .Statement ..)]] => (expand offer ext left).pair (expand offer ext right)
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,fn@(.production .FunctionDeclaration ..)]] =>
    .check (ext && offer fn)
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,fn@(.production .FunctionDeclaration ..),
        .terminal _,stmt@(.production .Statement ..)]] =>
    (Query.check (ext && offer fn)).pair (expand offer ext stmt)
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,stmt@(.production .Statement ..),
        .terminal _,fn@(.production .FunctionDeclaration ..)]] =>
    (Query.check (ext && offer fn)).pair (expand offer ext stmt)
  | .production .Statement _ _ [.production .IfStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,f@(.production .FunctionDeclaration ..),
        .terminal _,g@(.production .FunctionDeclaration ..)]] =>
    .check (ext && offer f && offer g)
  | x@(.production .Statement _ _ [.production .TryStatement ..]) =>
    if attempt ext x then
      .all ((Exceptions.lists x).attach.map fun y => expand offer ext y.val)
    else .given x
  | .production .Statement _ _ [.production .WithStatement _ _
      [.terminal _,.terminal _,.production .Expression ..,.terminal _,stmt@(.production .Statement ..)]] =>
    (Query.check ext).pair (expand offer ext stmt)
  | x@(.production .Statement _ _ [.production .LabelledStatement _ _
      [.production .LabelIdentifier ..,.terminal sep,.production .LabelledItem _ _
        [stmt@(.production .Statement ..)]]]) =>
    (Query.check (ext && spelling sep == [58] && !isLabelledFunction x)).pair (expand offer ext stmt)
  | .production .Statement _ _ [.production .BreakStatement _ _ [.terminal _,.terminal _]] => .done
  | x@(.production .Statement ..) => .given x
  | _ => .check false
termination_by x => sizeOf x
decreasing_by
  all_goals subst_vars; first | exact (Exceptions.below y.property).smaller | simp; omega

def combined (offer : Node → Bool) (ext : Bool) (x : Node) : Query := .all ((Switch.branches x).map (expand offer ext))
def branches (offer : Node → Bool) (ext : Bool) (x : Node) := (combined offer ext x).todo
def test (offer : Node → Bool) (ext : Bool) (x : Node) := Switch.test offer ext x && (combined offer ext x).good

theorem notLabelled (yes : test offer ext x = true) : isLabelledFunction x = false :=
  Switch.notLabelled (Bool.and_eq_true_iff.mp yes).1

def All (P : Node → Prop) (q : Query) := q.good = true ∧ ∀ y ∈ q.todo, P y

variable {P : Node → Prop} {u v : Query} {b : Bool}

theorem All.pair (h : All P (u.pair v)) : All P u ∧ All P v :=
  ⟨⟨(Bool.and_eq_true_iff.mp h.1).1,fun _ m => h.2 _ (List.mem_append_left _ m)⟩,
   ⟨(Bool.and_eq_true_iff.mp h.1).2,fun _ m => h.2 _ (List.mem_append_right _ m)⟩⟩

theorem All.check (h : All P (.check b)) : b = true := h.1

theorem All.given (h : All P (.given x)) : P x := h.2 x (.head _)

theorem All.group {qs : List Query} (h : All P (.all qs)) (m : u ∈ qs) : All P u :=
  ⟨List.all_eq_true.mp h.1 _ m,fun y mem => h.2 y (List.mem_flatMap.mpr ⟨_,m,mem⟩)⟩

theorem All.each (h : All P (.all ((Exceptions.lists x).attach.map fun y => expand offer ext y.val)))
    (m : y ∈ Exceptions.lists x) : All P (expand offer ext y) :=
  h.group (List.mem_map.mpr ⟨⟨_,m⟩,List.mem_attach ..,rfl⟩)

theorem All.start (yes : test offer ext x = true) (ih : ∀ y ∈ branches offer ext x, P y)
    (m : y ∈ Switch.branches x) : All P (expand offer ext y) :=
  All.group (P := P) ⟨(Bool.and_eq_true_iff.mp yes).2,ih⟩ (List.mem_map_of_mem m)

theorem plain (h : All P (expand offer ext x)) : isLabelledFunction x = false := by
  rw [expand.eq_def] at h
  split at h <;> try rfl
  · simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp h.pair.1.check).2
  · simpa [Query.given] using h.1
  · cases h.check


def Reach (x y : Node) := Within x y ∧ ∃ ts ρ xs, y = .production .Statement ts ρ xs

theorem Reach.up (h : Reach y z) (w : Within x y) : Reach x z := ⟨w.trans h.1,h.2⟩

theorem found {x : Node} (h : y ∈ (expand offer ext x).todo) : Reach x y := by
  rw [expand.eq_def] at h
  split at h <;> subst_vars
  · exact (found h).up ⟨[0],rfl⟩
  · rcases List.mem_append.mp h with a|b
    · exact (found a).up ⟨[0],rfl⟩
    · exact (found b).up ⟨[1],rfl⟩
  · split at h
    · contradiction
    · exact (found h).up ⟨[0],rfl⟩
  · contradiction
  · contradiction
  · exact (found h).up ⟨[0,0,1],rfl⟩
  · exact (found h).up ⟨[0,4],rfl⟩
  · rcases List.mem_append.mp h with a|b
    · exact (found a).up ⟨[0,4],rfl⟩
    · exact (found b).up ⟨[0,6],rfl⟩
  · contradiction
  · exact (found h).up ⟨[0,6],rfl⟩
  · exact (found h).up ⟨[0,4],rfl⟩
  · contradiction
  · split at h
    · obtain ⟨u,m,h⟩ := List.mem_flatMap.mp h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact (found h).up (Exceptions.below v.property).position
    · cases List.mem_singleton.mp h
      exact ⟨.self _,_,_,_,rfl⟩
  · exact (found h).up ⟨[0,4],rfl⟩
  · exact (found h).up ⟨[0,2,0],rfl⟩
  · contradiction
  · cases List.mem_singleton.mp h
    exact ⟨.self _,_,_,_,rfl⟩
  · contradiction
termination_by sizeOf x
decreasing_by
  all_goals subst_vars; first | exact (Exceptions.below v.property).smaller | simp; omega

theorem locate (mem : y ∈ branches offer ext x) :
    Below x y ∧ ∃ ts ρ xs, y = .production .Statement ts ρ xs := by
  obtain ⟨u,m,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨z,inside,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := found h
  have sub := Switch.below inside
  exact ⟨⟨sub.position.trans a,Nat.lt_of_le_of_lt a.le sub.smaller⟩,b⟩

theorem below (mem : y ∈ branches offer ext x) : Below x y := (locate mem).1

theorem production (mem : y ∈ branches offer ext x) : ∃ ts ρ xs, y = .production .Statement ts ρ xs :=
  (locate mem).2

theorem tag (mem : y ∈ branches offer ext x) : y.symbol = some .Statement := by
  obtain ⟨_,_,_,rfl⟩ := production mem
  rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested
