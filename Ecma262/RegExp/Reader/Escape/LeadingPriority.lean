module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.BuildAt

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leading
open Grammar PatternGrammar Respell.AnnexMixed
open Chart.LexicalTotal.Rank (allowed emptyAtom zero)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {ts rest : Grammar.Stream} {rhs : List Atom} {p : CodePoint}

/-- The grammar-wide nullability certificate applies even to competitors
with different end positions and without any priority checks. -/
theorem shorter (safe : rhs.all (allowed false)) (ne : rhs.all emptyAtom = false)
    (d : Derives grammar env rhs ts rest) : rest.length < ts.length := by
  obtain ⟨d⟩ := d
  obtain ⟨part,eq⟩ := d.suffix
  cases part with
  | nil =>
    have same : ts = rest := eq
    have bad := zero d safe (congrArg _ same)
    rw [ne] at bad;contradiction
  | cons => rw [eq]; simp; omega

private theorem two {a : Atom} {more : List Atom}
    (ok : allowed false a) (ne : emptyAtom a = false) (safe : more.all (allowed false))
    (pos : more.all emptyAtom = false)
    (d : Derives grammar env (a :: more) (input [p]) rest) : False := by
  obtain ⟨_,first,last⟩ := (Chart.Body.cons_iff _).mp d
  have small := shorter (by simp [ok]) (by simp [ne]) first
  have large := shorter safe pos last
  rw [show (input [p]).length = 1 from rfl] at small
  omega

/-- At the final point neither a short hex escape nor a Unicode escape
can be complete. The prefix alone (x or u) doesn't settle priority. -/
theorem noHex (d : Derives grammar env [.call .HexEscapeSequence []] (input [p]) rest) : False := by
  obtain ⟨r,_,mem,_,_,sub,_⟩ := Notation.alternative_iff.mp d
  change r ∈ rulesHexEscapeSequence at mem
  cases List.mem_singleton.mp mem
  exact two rfl rfl rfl rfl sub

theorem noUnicode (d : Derives grammar env [.call .RegExpUnicodeEscapeSequence single]
    (input [p]) rest) : False := by
  obtain ⟨r,_,mem,_,on,sub,_⟩ := Notation.alternative_iff.mp d
  rw [binding rfl] at sub
  change r ∈ rulesRegExpUnicodeEscapeSequence at mem
  simp only [rulesRegExpUnicodeEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact two rfl rfl rfl rfl sub

/-- In this mode only the six single-letter class escapes survive. -/
theorem classOnly (d : Derives grammar env [.call .CharacterClassEscape single]
    (input [p]) rest) : p.val ∈ [100,68,115,83,119,87] := by
  obtain ⟨r,_,mem,_,on,sub,_⟩ := Notation.alternative_iff.mp d
  change r ∈ rulesCharacterClassEscape at mem
  simp only [rulesCharacterClassEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | contradiction | skip
  all_goals
    obtain ⟨ps,eq,word⟩ := Notation.chars_iff.mp sub
    rcases ps with _|⟨q,ps⟩ <;> simp [input] at word eq
    simp [eq.1,word.1]

/-- DecimalEscape cannot win the Annex B capture-count guard. This
also covers 8 and 9, where the eventual alternative is identity. -/
theorem noDecimal (d : matchesRule grammar (productions grammar) env (input [p]) rulesAtomEscape_B[1]) :
    False := by
  obtain ⟨_,part,rest,eq,guard,sub⟩ := d
  change Derives grammar env [.call .DecimalEscape []] (input [p]) rest at sub
  have size := shorter rfl rfl sub
  have ends : rest = [] := List.length_eq_zero_iff.mp (by rw [show (input [p]).length = 1 from rfl] at size;omega)
  subst rest
  rw [List.append_nil] at eq
  subst part
  obtain ⟨read⟩ := sub
  have firsts := begins read
  rw [AnnexAudit.Priority.spelled] at firsts
  change AnnexAudit.Priority.allows [[49],[50],[51],[52],[53],[54],[55],[56],[57]] [p.val] = true at firsts
  change decide (numeralValue 10 [p.val] ≤ 0) = true at guard
  simp [AnnexAudit.Priority.allows,List.isPrefixOf] at firsts
  simp [numeralValue] at guard
  split at guard <;> omega

private theorem notIdentity (h : Derives grammar env [.call .IdentityEscape charArgs] (input [99]) rest) :
    False := by
  obtain ⟨r,mem,body⟩ := Bound.descend [99] (ts := []) rfl h
  change r ∈ [⟨[(.UnicodeMode,false)],[.call .SourceCharacterIdentityEscape named],.always⟩] at mem
  cases List.mem_singleton.mp mem
  obtain ⟨r,part,mem,eq,_,read,check⟩ := Notation.alternative_iff.mp body
  change r ∈ rulesSourceCharacterIdentityEscape at mem
  simp only [rulesSourceCharacterIdentityEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals
    rw [binding rfl] at read
    have e := Bound.source (p := 99) (ts := []) read
    subst rest
    rw [List.append_nil,List.append_nil] at eq
    subst part
    contradiction

/-- The c needs a subsequent AsciiLetter, and the identity production
explicitly excludes c even in the no-named-groups pass. -/
theorem noC (h : Derives grammar env [.call .AtomEscape atomArgs] (input [99]) rest) : False := by
  obtain ⟨r,mem,body⟩ := Bound.descend [99] (ts := []) rfl h
  change r ∈ [⟨[],[.call .CharacterEscape charArgs],.always⟩] at mem
  cases List.mem_singleton.mp mem
  obtain ⟨r,mem,sub⟩ := Bound.descend [99] (ts := []) rfl body
  change r ∈ [⟨[],[.chars [99],.call .AsciiLetter []],.always⟩,
    ⟨[],[.call .IdentityEscape charArgs],.always⟩] at mem
  rcases List.mem_cons.mp mem with rfl|h
  · exact two (p := 99) rfl rfl rfl rfl sub
  · cases List.mem_singleton.mp h
    exact notIdentity sub



/-- A potential quantifier character is itself consumed by the escape.
The only one-character ExtendedAtom starting with a backslash requires
a following c, which cannot start a Quantifier. -/
theorem noQuantifier (p : CodePoint) :
    ¬matchesRule grammar (productions grammar) env (input [92,p]) rulesTerm_B[5] := by
  rintro ⟨_,_,rest,_,_,d⟩
  change Derives grammar env [.call .ExtendedAtom named,.call .Quantifier []] _ _ at d
  obtain ⟨mid,atom,q⟩ := (Chart.Body.cons_iff _).mp d
  have nonempty := shorter rfl rfl q
  obtain ⟨r,mem,sub⟩ := Bound.descend [92] rfl (ts := input [p]) atom
  change r ∈ [⟨[],[.chars [92],.call .AtomEscape atomArgs],.always⟩,
    ⟨[],[.chars [92],.look true [[.word [[99]]]]],.always⟩,
    ⟨[],[.call .ExtendedPatternCharacter []],.always⟩] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp sub
    cases Bound.one 92 (ts := input [p]) a
    have size := shorter rfl rfl b
    rw [show (input [p]).length = 1 from rfl] at size
    omega
  · obtain ⟨_,a,b⟩ := (Chart.Body.cons_iff _).mp sub
    cases Bound.one 92 (ts := input [p]) a
    cases Bound.look b
    have c : p = 99 := by
      obtain ⟨look⟩ := b
      cases look with
      | look check _ =>
        apply Fin.ext
        change p.val = 99
        simpa [ahead,input,spelling] using check
    subst p
    exact Bound.no_quant (p := 99) (ts := []) (by decide) q
  · obtain ⟨r,part,mem,eq,_,b,cond⟩ := Notation.alternative_iff.mp sub
    change r ∈ rulesExtendedPatternCharacter at mem
    cases List.mem_singleton.mp mem
    rw [binding rfl] at b
    cases Bound.source (p := 92) (ts := input [p]) b
    cases List.append_cancel_right eq
    contradiction

theorem termPriority (notAssertion : p.val ∉ [98,66]) :
    firstMatch grammar (productions grammar) env .Term (input [92,p]) rulesTerm_B[6] := by
  intro _
  refine ⟨rulesTerm_B.take 6,[],rfl,?_⟩
  intro prior mem
  change prior ∈ rulesTerm_B.take 5 ++ [rulesTerm_B[5]] at mem
  rcases List.mem_append.mp mem with old|last
  · have bad : (rulesTerm_B.take 5).all (Bound.absent [92,p.val]) := by
      simp [rulesTerm_B,Bound.absent,starts,start,AnnexAudit.Priority.initial,clash,List.isPrefixOf]
      simp at notAssertion
      grind
    exact Bound.exclude (ps := [92,p]) (tail := []) (List.all_eq_true.mp bad prior old)
  · cases List.mem_singleton.mp last
    exact noQuantifier p

theorem atomPriority (other : p.val ∉ [100,68,115,83,119,87]) :
    firstMatch grammar (productions grammar) env .AtomEscape (input [p]) rulesAtomEscape_B[3] := by
  intro _
  refine ⟨rulesAtomEscape_B.take 3,rulesAtomEscape_B.drop 4,rfl,?_⟩
  intro r mem
  change r ∈ [rulesAtomEscape_B[0],rulesAtomEscape_B[1],rulesAtomEscape_B[2]] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact fun h => Bool.noConfusion (h.1 _ _ (.head _))
  · exact noDecimal
  · rintro ⟨_,_,_,_,_,body⟩
    exact other (classOnly body)

end Ecma262.RegExp.Reader.Leading
