module

public import Ecma262.RegExp.Input

@[expose] public section

namespace Ecma262.RegExp.AnnexAudit
open Grammar PatternGrammar

/- Annex B, Regular Expressions Patterns. The priority test compares
alternative productions at the same position and with the same parameters.
It is independent of how many symbols the chosen alternative consumes. -/
theorem earliest {α : Type} {P : α → Prop} {a b : α}
    (ha : P a) (hb : P b) (as bs xs ys : List α)
    (same : as ++ a :: xs = bs ++ b :: ys)
    (left : ∀ z ∈ as, ¬P z) (right : ∀ z ∈ bs, ¬P z) : a = b := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact (List.cons.inj same).1
    | cons z zs =>
      have eq := (List.cons.inj same).1
      exact (right z (.head _) (eq ▸ ha)).elim
  | cons z zs ih =>
    cases bs with
    | nil =>
      have eq := (List.cons.inj same).1
      exact (left z (.head _) (eq.symm ▸ hb)).elim
    | cons u us =>
      exact ih us (List.cons.inj same).2 (fun x h => left x (.tail _ h))
        (fun x h => right x (.tail _ h))

theorem unique_production (priority : orderedChoice c nt)
    (left : firstMatch c g env nt source a) (right : firstMatch c g env nt source b)
    (ha : matchesRule c g env source a) (hb : matchesRule c g env source b) : a = b := by
  obtain ⟨as,xs,ea,la⟩ := left priority
  obtain ⟨bs,ys,eb,lb⟩ := right priority
  exact earliest ha hb as bs xs ys (ea.symm.trans eb) la lb

open PatternGrammar.Priority (eligible eligible_iff contender)

theorem unique_eligible (priority : orderedChoice c nt)
    (left : eligible c ⟨nt,env,source,a⟩) (right : eligible c ⟨nt,env,source,b⟩)
    (ha : contender c (eligible c) env source a)
    (hb : contender c (eligible c) env source b) : a = b := by
  obtain ⟨as,xs,ea,la⟩ := (eligible_iff _ _).mp left priority
  obtain ⟨bs,ys,eb,lb⟩ := (eligible_iff _ _).mp right priority
  exact earliest ha hb as bs xs ys (ea.symm.trans eb) la lb

/-- Even when the ambient pattern contains forward captures, an eligible
DecimalEscape wins over both octal and identity escape interpretations.
The decimal derivation includes its negative DecimalDigit lookahead. -/
theorem decimal_priority {count : Nat} {named : Bool} {env : Env} {part rest : Stream}
    (bmp : env .UnicodeMode = false)
    (number : Derivation (config true false named count) (productions (config true false named count))
      env [.call .DecimalEscape []]
      (part ++ rest) rest) (nested : recursivelyOrdered number)
    (bound : numeralValue 10 (spelling part) ≤ count)
    (first : eligible (config true false named count) ⟨.AtomEscape,env,part ++ rest,r⟩)
    (hit : contender (config true false named count) (eligible (config true false named count))
      env (part ++ rest) r) : r = rulesAtomEscape_B[1] := by
  refine unique_eligible rfl first ((eligible_iff _ _).mpr ?_) hit ?_
  · intro _
    refine ⟨rulesAtomEscape_B.take 1,rulesAtomEscape_B.drop 2,rfl,?_⟩
    intro prior h matchPrior
    obtain rfl := List.mem_singleton.mp h
    have on : env .UnicodeMode = true := matchPrior.1 .UnicodeMode true (.head _)
    rw [bmp] at on
    contradiction
  · refine ⟨?_,part,rest,rfl,decide_eq_true bound,number,nested⟩
    intro p b h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact bmp

/-- Under Annex B a quantifier attached to a lookahead cannot be left
to the following term. No such priority rule applies to a lookbehind. -/
theorem quantified_assertion_priority {count : Nat} {named : Bool} {env : Env}
    {part rest : Stream} (bmp : env .UnicodeMode = false)
    (both : Derivation (config true false named count) (productions (config true false named count)) env
      [.call .QuantifiableAssertion [.pass .NamedCaptureGroups],.call .Quantifier []]
      (part ++ rest) rest) (nested : recursivelyOrdered both)
    (first : eligible (config true false named count) ⟨.Term,env,part ++ rest,r⟩)
    (hit : contender (config true false named count) (eligible (config true false named count))
      env (part ++ rest) r) : r = rulesTerm_B[3] := by
  refine unique_eligible rfl first ((eligible_iff _ _).mpr ?_) hit ?_
  · intro _
    refine ⟨rulesTerm_B.take 3,rulesTerm_B.drop 4,rfl,?_⟩
    intro prior h matchPrior
    have cond : (.UnicodeMode,true) ∈ prior.conditions := by
      simp [rulesTerm_B] at h
      rcases h with rfl|rfl|rfl <;> exact .head _
    have on : env .UnicodeMode = true := matchPrior.1 _ _ cond
    rw [bmp] at on
    contradiction
  · refine ⟨?_,part,rest,rfl,rfl,both,nested⟩
    intro p b h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact bmp

section
variable {m : Mode} {d dir : Direction} {input : List m.Character}
variable {x : MatchState input.length} {k : Continuation d x}

/-- MatchTwoAlternatives retries exactly when the whole first route,
including its continuation, fails. The right route uses the original
state, so captures from the failed route cannot leak. -/
theorem fallback {left right : Matcher m d} (failed : left input x k = none) :
    matchTwoAlternatives left right input x k = right input x k := by
  simp [matchTwoAlternatives,failed]

theorem committed {left right : Matcher m d} (won : left input x k = some result) :
    matchTwoAlternatives left right input x k = some result := by
  simp [matchTwoAlternatives,won]

/-- CompileAssertion runs the test with the identity continuation.
When the left branch succeeds its captures are committed even if the
outer continuation subsequently fails. This holds in both directions. -/
theorem positive_atomic {left right : Matcher m dir}
    (hit : runMatcher left input x = some (.ok y)) :
    lookaround (matchTwoAlternatives left right) true input x k =
      k {x with captures := y.captures} (Direction.refl d x.index) := by
  have h : runMatcher (matchTwoAlternatives left right) input x = some (.ok y) :=
    committed hit
  simp [lookaround,h]

theorem negative_requires_both {left right : Matcher m dir}
    (clean : ∀ e, runMatcher left input x ≠ some (.error e))
    (clean' : ∀ e, runMatcher right input x ≠ some (.error e))
    (accepted : k x (d.refl _) ≠ none) :
    lookaround (matchTwoAlternatives left right) false input x k ≠ none ↔
      runMatcher left input x = none ∧ runMatcher right input x = none := by
  cases l : runMatcher left input x with
  | none =>
    have h : runMatcher (matchTwoAlternatives left right) input x = runMatcher right input x :=
      fallback l
    cases r : runMatcher right input x with
    | none => simp [lookaround,h,r,accepted]
    | some a =>
      cases a with
      | error e => exact (clean' e r).elim
      | ok y => simp [lookaround,h,r]
  | some a =>
    cases a with
    | error e => exact (clean e l).elim
    | ok y =>
      have h : runMatcher (matchTwoAlternatives left right) input x = some (.ok y) :=
        committed l
      simp [lookaround,h]

/-- Reversing the direction reverses concatenation, never the source
order of alternatives. The left alternative may still fail when its
lexically earlier neighbour is applied as the sequel. -/
theorem backward_choice (prior left right : Matcher m .backward) :
    matchSequence prior (matchTwoAlternatives left right) =
      matchTwoAlternatives (matchSequence prior left) (matchSequence prior right) := by
  rfl

theorem forward_choice (left right later : Matcher m .forward) :
    matchSequence (matchTwoAlternatives left right) later =
      matchTwoAlternatives (matchSequence left later) (matchSequence right later) := by
  rfl

theorem undefined_backreference (rec : Record m)
    (missing : x.captures[i]? = some none) :
    backreferenceMatcher rec [i+1] input x k = k x (d.refl _) := by
  have h : participatingCapture x.captures [i+1] = .ok none := by
    simp [participatingCapture,missing]
    rfl
  simp [backreferenceMatcher,h]

/-- Even for a backward backreference the characters within both
compared segments are in source order. The only directional change is
where the candidate range starts and where matching resumes. -/
theorem backward_reference (rec : Record m)
    (present : x.captures[i]? = some (some r))
    (fits : r.stop - r.start ≤ x.index)
    (equal : ((input.drop (x.index - (r.stop - r.start))).take (r.stop - r.start)).map
        (canonicalize m rec.ignoreCase) =
      ((input.drop r.start).take (r.stop - r.start)).map (canonicalize m rec.ignoreCase)) :
    runMatcher (backreferenceMatcher (d := .backward) rec [i+1]) input x =
      some (.ok ⟨x.index - (r.stop - r.start),Nat.le_trans (Nat.sub_le ..) x.bounded,x.captures⟩) := by
  have h : participatingCapture x.captures [i+1] = .ok (some r) := by
    simp [participatingCapture,present]
    rfl
  simp [runMatcher,backreferenceMatcher,h,consume,Direction.remaining,fits,
    Nat.min_eq_right (Nat.sub_le ..),equal]

/-- A quantified zero-width assertion with zero minimum cannot export
fresh captures. The no-progress check rejects its optional repetition.
An error from inside the assertion is still observable on the greedy
route and therefore excluded by the hypothesis. -/
theorem optional_assertion (test : Matcher m dir) (positive greedy : Bool)
    (base count : Nat) (hi : Option Nat)
    (clean : ∀ e, runMatcher test input (clearCaptures x base count) ≠ some (.error e)) :
    repeatMatcher (lookaround test positive) base count greedy input 0 hi x k = k x (d.refl _) := by
  have same : (clearCaptures x base count).index = x.index := rfl
  rw [repeatMatcher]
  split
  · rfl
  · cases h : runMatcher test input (clearCaptures x base count) with
    | none =>
      cases positive <;> cases greedy <;> simp [lookaround,h,same] <;>
        cases k x (d.refl _) <;> rfl
    | some result =>
      cases result with
      | error e => exact (clean e h).elim
      | ok y =>
        cases positive <;> cases greedy <;> simp [lookaround,h,same] <;>
          cases k x (d.refl _) <;> rfl

end
end Ecma262.RegExp.AnnexAudit
