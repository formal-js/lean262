module

public import Ecma262.RegExp.Reader.Escape.Printable

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.GroupBounds
open Grammar PatternGrammar

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

abbrev web := config true false false 0
def src : Source := [40,63,58,41]

/-- A finite closed table of constraints on the substrings of (?:).
Every unlisted nonterminal and every other word is unrestricted. This
is used solely to *exclude* higher-priority Annex B competitors. -/
private def segments : List (List Nat) :=
  [[],[40],[63],[58],[41],[40,63],[63,58],[58,41],[40,63,58],[63,58,41],[40,63,58,41]]

private def focus : List NT :=
  [.SourceCharacter,.Term,.Assertion,.QuantifiableAssertion,.Atom,.ExtendedAtom,.Quantifier,
   .QuantifierPrefix,.PatternCharacter,.ExtendedPatternCharacter,.Disjunction,.Alternative,
   .GroupSpecifier,.GroupName,.CharacterClass,.InvalidBracedQuantifier]

private def restricted (nt : NT) (xs : List Nat) : Bool :=
  match nt with
  | .SourceCharacter => xs.length == 1
  | .Quantifier | .QuantifierPrefix => xs == [63]
  | .PatternCharacter | .ExtendedPatternCharacter => xs == [58]
  | .Term | .Atom | .ExtendedAtom => xs == [58] || xs == [40,63,58,41]
  | .Disjunction | .Alternative => xs.isEmpty || xs == [58] || xs == [40,63,58,41]
  | _ => false

private def allowed (nt : NT) (xs : List Nat) :=
  !focus.contains nt || !segments.contains xs || restricted nt xs

private def piece : Atom → List Nat → Bool
  | .call nt _,xs => allowed nt xs
  | .chars text,xs | .word text,xs => xs == text
  | .char _,xs => xs.length == 1
  | .look ..,xs | .noLT,xs => xs.isEmpty
  | .token ..,_ => true
  | .opt a,xs => xs.isEmpty || piece a xs

private def fits : List Atom → List Nat → Bool
  | [],xs => xs.isEmpty
  | a :: rhs,xs => (List.range (xs.length + 1)).any fun n =>
      piece a (xs.take n) && fits rhs (xs.drop n)

private theorem checked : (focus.all fun n => (productions web n).all fun r =>
    segments.all fun xs => !r.check.holds web xs || !fits r.rhs xs || restricted n xs) = true := by
  decide +kernel

private theorem closed {n r xs} (mem : r ∈ productions web n) (holds : r.check.holds web xs)
    (h : fits r.rhs xs = true) : allowed n xs = true := by
  unfold allowed
  by_cases a : n ∈ focus
  · by_cases b : xs ∈ segments
    · have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked n a) r mem) xs b
      simp [holds,h] at ok
      simp [ok]
    · simp [b]
  · simp [a]

private theorem cons {a rhs x y} (first : piece a x = true) (tail : fits rhs y = true) :
    fits (a :: rhs) (x ++ y) = true := by
  rw [fits]
  exact List.any_eq_true.mpr ⟨x.length,by simp;omega,by simp [first,tail]⟩

private theorem possible (d : Chart.D web env body ts rest) :
    fits body (spelling (d.forest.flatMap Node.span)) = true := by
  induction d with
  | done => rfl
  | @chars _ _ _ _ _ ps eq _ ih =>
    subst_vars
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact cons (by simp [piece,input,List.flatMap_map]; induction ps <;> simp_all) ih
  | word eq _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact cons (by simp [piece,eq]) ih
  | char _ _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact cons rfl ih
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact cons (x := []) rfl ih
  | take _ ih =>
    rw [fits] at ih ⊢
    obtain ⟨i,mem,hit⟩ := List.any_eq_true.mp ih
    obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp hit
    exact List.any_eq_true.mpr ⟨i,mem,Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inr ok),tail⟩⟩
  | call mem _ sub check _ ih tail =>
    rw [List.append_cancel_right sub.forest_span] at ih
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact cons (closed mem check ih) tail
  | token _ _ _ ih =>
    rw [Derivation.forest,List.flatMap_cons,Node.span,spelling,List.flatMap_append]
    exact cons rfl ih

private theorem notMatched (env : Env) {r : Rule}
    (excluded : ((List.range 5).all fun n => !fits r.rhs ([40,63,58,41].take n)) = true) :
    ¬ matchesRule web (productions web) env (input src) r := by
  rintro ⟨_,part,rest,eq,_,⟨d⟩⟩
  have ok := possible d
  rw [show d.forest.flatMap Node.span = part from
    List.append_cancel_right (d.forest_span.trans eq)] at ok
  have full : [40,63,58,41] = spelling part ++ spelling rest := by
    change spelling (input src) = _
    rw [eq,spelling,List.flatMap_append]; rfl
  have len := congrArg List.length full
  simp only [List.length_cons,List.length_nil,List.length_append] at len
  have no := List.all_eq_true.mp excluded (spelling part).length (List.mem_range.mpr (by omega))
  rw [full,List.take_left,ok] at no
  contradiction

private theorem disabled {env : Env} {r : Rule} (h : env .UnicodeMode = false)
    (on : (.UnicodeMode,true) ∈ r.conditions) :
    ¬ matchesRule web (productions web) env (input src) r :=
  fun m => Bool.noConfusion (h.symm.trans (m.1 _ _ on))

theorem term {env : Env} (h : env .UnicodeMode = false) :
    firstMatch web (productions web) env .Term (input src) rulesTerm_B[6] := by
  intro _
  refine ⟨rulesTerm_B.take 6,[],rfl,?_⟩
  intro r mem
  change r ∈ [rulesTerm_B[0],rulesTerm_B[1],rulesTerm_B[2],rulesTerm_B[3],rulesTerm_B[4],rulesTerm_B[5]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact disabled h (.head _) | exact notMatched env (by decide +kernel)

theorem extended (env : Env) :
    firstMatch web (productions web) env .ExtendedAtom (input src) rulesExtendedAtom[5] := by
  intro _
  refine ⟨rulesExtendedAtom.take 5,rulesExtendedAtom.drop 6,rfl,?_⟩
  intro r mem
  change r ∈ [rulesExtendedAtom[0],rulesExtendedAtom[1],rulesExtendedAtom[2],
    rulesExtendedAtom[3],rulesExtendedAtom[4]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact notMatched env (by decide +kernel)

end Ecma262.RegExp.Reader.Respell.GroupBounds
