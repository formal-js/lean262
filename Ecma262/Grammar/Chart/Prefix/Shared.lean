module

public import Ecma262.Grammar.Chart.Prefix.Scoped
public import Ecma262.Grammar.Chart.Prefix.Decisions
import Std.Data.HashSet

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Prefix
open ASI

variable {ε : Type} {c : Config} {t : Token} {rest : Stream}

def inside (root x : Point) := x.before <:+ root.before

theorem inside_step (root : Point) (x y : Point) (h : inside root x)
    (move : Edge c t rest x y) : inside root y := by
  cases move with
  | prior =>
    obtain ⟨p,h⟩ := h
    exact ⟨p ++ _,by rw [List.append_assoc]; exact h⟩
  | take | call | restricted => exact h

/-- Each point is at a suffix of the root prefix. Drop from the same
stream as the chart, recovering the shared tail and all leading trivia. -/
theorem source_eq {root x : Point} (h : inside root x)
    (src : Stream) (eq : src = root.before ++ t :: rest) :
    src.drop (root.before.length - x.before.length) = x.before ++ t :: rest := by
  obtain ⟨p,h⟩ := h
  rw [eq,← h,List.length_append,Nat.add_sub_cancel,List.append_assoc,List.drop_left]

def advanceFrom (root : Point) (find : Lookup c ε) (t : Token) (rest : Stream)
    (test : Filter) (src : Stream) (eq : src = root.before ++ t :: rest)
    (x : Point) (h : inside root x) :
    Except ε (Graph.Expansion (Edge c t rest) (Hit c t test) x) := do
  let direct ← now find t test x
  let p ← pastFrom find t rest x _ (source_eq h src eq)
  let j ← jump find t rest x
  return ⟨direct,p.val ++ j.val,fun y => by
    rw [List.mem_append,p.property,j.property,edge_iff]⟩

private theorem pastFrom_eq (find : Lookup c ε) (t : Token) (rest : Stream)
    (x : Point) (src : Stream) (eq : src = x.before ++ t :: rest) :
    pastFrom find t rest x src eq = past find t rest x := by subst src; rfl

theorem advanceFrom_eq (root : Point) (find : Lookup c ε) (t : Token) (rest : Stream)
    (test : Filter) (src : Stream) (eq : src = root.before ++ t :: rest)
    (x : Point) (h : inside root x) :
    advanceFrom root find t rest test src eq x h = expand find t rest test x := by
  unfold advanceFrom
  erw [pastFrom_eq]
  rfl

def sharedQuery (find : Lookup c ε) (exhausted : ε) (fuel : Nat) (t : Token) (rest : Stream)
    (test : Filter) (x : Point) (src : Stream) (eq : src = x.before ++ t :: rest) :
    Except ε (Decidable (Reached c t rest test x)) := do
  let path ← Graph.searchWithin (inside_step x) (advanceFrom x find t rest test src eq)
    exhausted x fuel {} [⟨x,id⟩] (by simp [Graph.Invariant]) (by simp [inside])
  return @decidable_of_iff _ _ path_iff path

theorem sharedQuery_eq (find : Lookup c ε) (exhausted : ε) (fuel : Nat) (t : Token)
    (rest : Stream) (test : Filter) (x : Point) (src : Stream) (eq : src = x.before ++ t :: rest) :
    sharedQuery find exhausted fuel t rest test x src eq = query find exhausted fuel t rest test x := by
  unfold sharedQuery
  erw [Graph.searchWithin_eq (inside_step x) _ (expand find t rest test) (advanceFrom_eq x find t rest test src eq)]
  rfl

end Ecma262.Grammar.Chart.Prefix
