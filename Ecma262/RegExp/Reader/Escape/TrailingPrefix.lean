module

public import Ecma262.RegExp.Reader.Escape.LeadingEscape

@[expose] public section

namespace Ecma262.RegExp.Reader.Trailing
open Grammar PatternGrammar Respell
open Respell.AnnexMixed Respell.AnnexMixed.Compact
open Leading (Reads appendTerm emptyAlternative)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

/-- Arbitrary strings of literal pattern characters. The delimiter and
line terminator restrictions for a lexical literal are separate. -/
def Plain (p : CodePoint) : Prop := [p.val] ∉ SyntaxCharacter ∧ p.val < 65536
def PlainText (xs : Source) := ∀ p ∈ xs, Plain p

variable {p q : CodePoint} {xs : Source} {tail rest : Grammar.Stream}

theorem Plain.simple (h : Plain p) : Mixed.Simple p.val := by
  simp [Plain,SyntaxCharacter] at h
  simp [Mixed.Simple];grind

theorem Plain.noQuant (h : Plain p) : p.val ∉ [42,43,63,123] := by
  have s := h.simple
  simp [Mixed.Simple] at s
  simp;grind

theorem earlierAtom (h : Plain p) : (rulesExtendedAtom.take 8).all (Bound.absent [p.val]) = true := by
  simp [Plain,SyntaxCharacter] at h
  simp [rulesExtendedAtom,Bound.absent,starts,start,AnnexAudit.Priority.initial,clash,List.isPrefixOf]
  grind

theorem earlierTerm (h : Plain p) : (rulesTerm_B.take 5).all (Bound.absent [p.val]) = true := by
  simp [Plain,SyntaxCharacter] at h
  simp [rulesTerm_B,Bound.absent,starts,start,AnnexAudit.Priority.initial,clash,List.isPrefixOf]
  grind

theorem atomWidth (h : Plain p) (read : Derives grammar env [.call .ExtendedAtom named]
    (input [p] ++ tail) rest) : rest = tail := by
  obtain ⟨r,m,sub⟩ := Bound.descend [p] (ts := tail) rfl read
  obtain ⟨mem,allowed⟩ := List.mem_filter.mp m
  change r ∈ rulesExtendedAtom.take 8 ++ [rulesExtendedAtom[8]] at mem
  rcases List.mem_append.mp mem with early|last
  · rw [Bool.not_eq_true'] at allowed
    exact Bool.noConfusion (allowed.symm.trans (List.all_eq_true.mp (earlierAtom h) r early))
  · cases List.mem_singleton.mp last
    obtain ⟨r,m,body⟩ := Bound.descend [p] (ts := tail) rfl sub
    change r ∈ rulesExtendedPatternCharacter at m
    cases List.mem_singleton.mp m
    exact Bound.source body

theorem noQuantifier (h : Plain p) (later : q.val ∉ [42,43,63,123]) :
    ¬matchesRule grammar (productions grammar) env (input [p] ++ (input [q] ++ tail)) rulesTerm_B[5] := by
  rintro ⟨_,_,_,_,_,pair⟩
  change Derives grammar env [.call .ExtendedAtom named,.call .Quantifier []] _ _ at pair
  obtain ⟨_,atom,quant⟩ := (Chart.Body.cons_iff _).mp pair
  cases atomWidth h atom
  exact Bound.no_quant later quant

theorem plainTerm (h : Plain p) (later : q.val ∉ [42,43,63,123]) :
    Reads .Term (input [q] ++ tail) [p] := by
  let sc := prod .SourceCharacter [p] [.terminal (input [p])]
  let ch := prod .ExtendedPatternCharacter [p] [sc]
  have sub : Read (input [q] ++ tail) .SourceCharacter [] [p] [.terminal (input [p])] := by
    apply unranked [.char .any] (.head _) rfl rfl
    intro body finish d good
    exact ⟨.char (p := p) rfl d,good,rfl⟩
  have read : Read (input [q] ++ tail) .ExtendedPatternCharacter [] [p] [sc] := by
    refine rankedAt 0 rulesExtendedPatternCharacter[0] (List.getElem_mem ..)
      rfl noConditions ?_ rfl rfl sub
    change (!excluded.contains [p.val]) = true
    simp [Plain,SyntaxCharacter] at h
    simp [excluded,h]
  have atom : Read (input [q] ++ tail) .ExtendedAtom named [p] [ch] :=
    rankedAt 8 rulesExtendedAtom[8] (List.getElem_mem ..) rfl noConditions rfl rfl (earlierAtom h) read
  refine ⟨_,.literal (some p.val),build rulesTerm_B[6] (List.getElem_mem ..) rfl off rfl ?_ atom,
    ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
  · intro _
    refine ⟨rulesTerm_B.take 6,[],rfl,?_⟩
    intro r mem
    change r ∈ rulesTerm_B.take 5 ++ [rulesTerm_B[5]] at mem
    rcases List.mem_append.mp mem with early|last
    · exact Bound.exclude (ps := [p]) (List.all_eq_true.mp (earlierTerm h) r early)
    · cases List.mem_singleton.mp last; exact noQuantifier h later
  · intro record
    change ∃ f, characterMatcher (d := .forward) record p.val = some f
    simp [characterMatcher,h.2]

theorem prelude (ok : PlainText xs) (p : CodePoint) :
    Reads .Alternative (input [92,p]) xs := by
  suffices more : ∀ ys, Reads .Alternative (input (xs ++ [92,p])) ys →
      Reads .Alternative (input [92,p]) (ys ++ xs) from more [] emptyAlternative
  induction xs with
  | nil => intro ys read;simpa using read
  | cons x xs ih =>
    intro ys read
    have rest : PlainText xs := fun v m => ok v (.tail _ m)
    have next : Reads .Term (input (xs ++ [92,p])) [x] := by
      cases xs with
      | nil => exact plainTerm (q := 92) (tail := input [p]) (ok x (.head _)) (by decide)
      | cons y zs =>
        exact plainTerm (q := y) (tail := input (zs ++ [92,p]))
          (ok x (.head _)) (rest y (.head _)).noQuant
    simpa using ih rest (ys ++ [x]) (appendTerm read next)

theorem constructed (ok : PlainText xs) (small : p.val < 65536) :
    Reads .Alternative [] (xs ++ [92,p]) := by
  by_cases c : p.val = 99
  · cases show p = 99 from Fin.ext c
    have before := prelude ok 99
    simpa using appendTerm (appendTerm before Leading.backslashCTerms.1) Leading.backslashCTerms.2
  · exact appendTerm (prelude ok p) (Leading.completeTerm small c)

end Ecma262.RegExp.Reader.Trailing
