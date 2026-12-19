module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks.Compiler
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Jumps.Labels

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
open Grammar

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def blockLists : Node → List Node
  | .production .Block _ _ [.terminal _,list@(.production .StatementList ..),.terminal _] => [list]
  | _ => []

def armLists : Node → List Node
  | .production .Catch _ _ [.terminal _,body]
  | .production .Finally _ _ [.terminal _,body]
  | .production .Catch _ _ [.terminal _,.terminal _,.production .CatchParameter ..,.terminal _,body] =>
    blockLists body
  | _ => []

/-- Stop at each arm's direct StatementList. A list in a default
initializer or in a nested function is not an arm of the try statement. -/
def lists : Node → List Node
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,arm]] =>
    blockLists body ++ armLists arm
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c,f]] =>
    blockLists body ++ armLists c ++ armLists f
  | _ => []

def blockTest (dup : Bool) : Node → Bool
  | x@(.production .Block _ _ [.terminal _,.terminal _])
  | x@(.production .Block _ _ [.terminal _,.production .StatementList ..,.terminal _]) =>
    Blocks.distinct x || dup
  | _ => false

def catchTest (dup : Bool) : Node → Bool
  | x@(.production .Catch _ _ [.terminal _,body])
  | x@(.production .Catch _ _ [.terminal _,.terminal _,.production .CatchParameter ..,.terminal _,body]) =>
    blockTest dup body && (match StatementErrors.checkCatch false x with
      | .ok () => true
      | _ => false)
  | _ => false

def finallyTest (dup : Bool) : Node → Bool
  | .production .Finally _ _ [.terminal _,body] => blockTest dup body
  | _ => false

/-- The standard catch condition suffices with or without the Annex B
relaxation. The recursive checks on child lists are independent. -/
def testWith (dup : Bool) : Node → Bool
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c@(.production .Catch ..)]] =>
    blockTest dup body && catchTest dup c
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,f@(.production .Finally ..)]] =>
    blockTest dup body && finallyTest dup f
  | .production .Statement _ _ [.production .TryStatement _ _ [.terminal _,body,c,f]] =>
    blockTest dup body && catchTest dup c && finallyTest dup f
  | _ => false

abbrev test := testWith false

variable {x y : Node}

private def Child (x y : Node) := Below x y ∧ ∃ t e cs, y = .production .StatementList t e cs

private theorem sub (p : Within x y) (h : Child y z) : Child x z := ⟨p.below h.1,h.2⟩

private theorem blockChild (m : y ∈ blockLists x) : Child x y := by
  unfold blockLists at m
  split at m
  · cases List.mem_singleton.mp m
    exact ⟨child (.tail _ (.head _)),_,_,_,rfl⟩
  · contradiction

private theorem armChild (m : y ∈ armLists x) : Child x y := by
  unfold armLists at m
  split at m
  · exact sub (child (.tail _ (.head _))).position (blockChild m)
  · exact sub (child (.tail _ (.head _))).position (blockChild m)
  · exact sub (child (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).position (blockChild m)
  · contradiction

private theorem nested (m : y ∈ lists x) : Child x y := by
  unfold lists at m
  split at m
  · refine sub (child (.head _)).position ?_
    rcases List.mem_append.mp m with b|c
    · exact sub (child (.tail _ (.head _))).position (blockChild b)
    · exact sub (child (.tail _ (.tail _ (.head _)))).position (armChild c)
  · refine sub (child (.head _)).position ?_
    rcases List.mem_append.mp m with before|f
    · rcases List.mem_append.mp before with b|c
      · exact sub (child (.tail _ (.head _))).position (blockChild b)
      · exact sub (child (.tail _ (.tail _ (.head _)))).position (armChild c)
    · exact sub (child (.tail _ (.tail _ (.tail _ (.head _))))).position (armChild f)
  · contradiction

theorem below (mem : y ∈ lists x) : Below x y := (nested mem).1

theorem production (mem : y ∈ lists x) : ∃ t e cs, y = .production .StatementList t e cs :=
  (nested mem).2

theorem tag (mem : y ∈ lists x) : y.symbol = some .StatementList := by
  obtain ⟨_,_,_,rfl⟩ := production mem
  rfl

theorem notLabelled (yes : testWith dup x = true) : isLabelledFunction x = false := by
  unfold testWith at yes
  split at yes <;> first | contradiction | rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
