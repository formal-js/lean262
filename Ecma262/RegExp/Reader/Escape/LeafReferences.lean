module

public import Ecma262.RegExp.Reader.Escape.LeafCharacter

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Config} {ρ : Env} {ts rest part : Grammar.Stream} {r : Rule}
    {root name : Node} {locs : List LocatedNode}

private theorem positive (ds : List Nat) (n : Nat) (pos : 0 < n) :
    0 < ds.foldl (fun acc d => 10 * acc + value d) n := by
  induction ds generalizing n with
  | nil => exact pos
  | cons d ds ih => exact ih (10 * n + value d) (by omega)

/-- Numeric references always begin with a nonzero digit. No
restriction on the number of following digits is needed. -/
theorem decimal (mem : r ∈ productions c .DecimalEscape)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest) : 0 < numeralValue 10 (spelling part) := by
  change _ ∈ rulesDecimalEscape at mem
  cases List.mem_singleton.mp mem
  rw [← List.append_cancel_right d.forest_span]
  generalize part ++ rest = start at d
  cases d with
  | @call _ head _ _ _ _ _ _ mem _ sub _ tail =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,sp,← List.append_cancel_right sub.forest_span]
    change _ ∈ rulesNonZeroDigit at mem
    have shape : ∃ n, head.rhs = [.chars [n]] ∧ 0 < value n := by
      simp only [rulesNonZeroDigit,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl,by decide⟩
    obtain ⟨n,e,pos⟩ := shape
    generalize (_ : Grammar.Stream) ++ (_ : Grammar.Stream) = inner at sub
    generalize head.rhs = rhs at e sub
    subst rhs
    cases sub with
    | chars h more =>
      cases more
      simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,
        AnnexAudit.Priority.spelled,h,List.singleton_append,numeralValue,List.foldl_cons]
      exact positive _ (10 * 0 + value n) (by omega)

private theorem indexed (all : ∀ l ∈ locs, l ∈ locatedNodes .GroupSpecifier root) :
    ∃ ns, locs.mapM (fun l => countLeftCapturingParensBefore root l.path) = some ns := by
  induction locs with
  | nil => exact ⟨[],rfl⟩
  | cons loc ls ih =>
    obtain ⟨v,head⟩ := UnicodeDisplay.numbered (all loc (.head _))
    obtain ⟨vs,tail⟩ := ih (fun l m => all l (.tail _ m))
    exact ⟨v :: vs,by rw [List.mapM_cons,head,tail];rfl⟩

/-- Backreference lookup is total on the matched group specifiers.
The entire list is kept when names are reused across alternatives. -/
theorem indices (hit : groupSpecifiersThatMatch root name = some locs) :
    ∃ ns, locs.mapM (fun l => countLeftCapturingParensBefore root l.path) = some ns := by
  apply indexed
  intro loc member
  simp only [groupSpecifiersThatMatch,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨wanted,_,groups,eq,rfl⟩ := hit
  obtain ⟨⟨l,n⟩,m,chosen⟩ := List.mem_filterMap.mp member
  dsimp only at chosen
  split at chosen
  · cases chosen;exact decoded eq _ m
  contradiction

end Ecma262.RegExp.Reader.Leaf
