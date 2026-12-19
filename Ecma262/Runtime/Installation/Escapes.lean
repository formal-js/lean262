module

public import Ecma262.Runtime.Conformance
public import Ecma262.Grammar.Notation.OneOf

@[expose] public section

namespace Ecma262.Runtime.Installation
open Grammar

namespace Escapes

variable {cfg : Config} {ρ : Env} {part suffix : Stream} {nt : NT}
  {text : List Nat} {words : List (List Nat)} {first : Atom} {body : List Atom}

theorem chars (parsed : Derives cfg ρ [.chars text] (part ++ suffix) suffix) :
    spelling part = text := by
  obtain ⟨ps,eq,matchText⟩ := Notation.chars_iff.mp parsed
  rw [List.append_cancel_right eq,Notation.spelling_input,matchText]

theorem oneOf (rows : productions cfg nt = Notation.rows .chars words)
    (parsed : Derives cfg ρ [.call nt []] (part ++ suffix) suffix) :
    spelling part ∈ words := by
  obtain ⟨_,member,actual⟩ := (Notation.rows_iff rows).mp parsed
  rwa [chars actual]

/-- Factor the consumed stream, retaining the actual suffix after each
piece. In particular, a lookahead at the end still sees that suffix. -/
theorem splitFirst (parsed : Derives cfg ρ (first :: body) (part ++ suffix) suffix) :
    ∃ left right, part = left ++ right ∧
      Derives cfg ρ [first] (left ++ (right ++ suffix)) (right ++ suffix) ∧
      Derives cfg ρ body (right ++ suffix) suffix := by
  obtain ⟨mid,⟨head⟩,⟨tail⟩⟩ := (Chart.Body.cons_iff first).mp parsed
  obtain ⟨right,rfl⟩ := tail.suffix
  obtain ⟨left,eq⟩ := head.suffix
  refine ⟨left,right,List.append_cancel_right (eq.trans (List.append_assoc ..).symm),?_,⟨tail⟩⟩
  rw [eq] at head
  exact ⟨head⟩

theorem append (left right : Stream) :
    spelling (left ++ right) = spelling left ++ spelling right := Grammar.spelling_append left right

theorem startsWith (parsed : Derives cfg ρ (.chars text :: body) (part ++ suffix) suffix) :
    ∃ tail, spelling part = text ++ tail := by
  obtain ⟨left,right,rfl,head,_⟩ := splitFirst parsed
  exact ⟨spelling right,by rw [append,chars head]⟩

theorem charsLook {b : Bool} {alts : List (List Look)}
    (parsed : Derives cfg ρ [.chars text,.look b alts] (part ++ suffix) suffix) :
    spelling part = text ∧ alts.any (fun xs => ahead xs suffix) = b := by
  obtain ⟨mid,head,⟨tail⟩⟩ := (Chart.Body.cons_iff _).mp parsed
  cases tail with
  | look test next => cases next; exact ⟨chars head,test⟩

theorem source (parsed : Derives cfg ρ [.call .SourceCharacter []] (part ++ suffix) suffix) :
    ∃ n, spelling part = [n] := by
  have row : productions cfg .SourceCharacter = [⟨[],[.char .any],.always⟩] := rfl
  obtain ⟨⟨d⟩,_⟩ := (Notation.single_row row).mp parsed
  generalize eq : part ++ suffix = ts at d
  cases d with
  | @char _ _ _ _ _ p _ next =>
    cases next
    have same : part = input [p] := List.append_cancel_right eq
    exact ⟨p.val,by rw [same]; rfl⟩

theorem noSyntaxLetter
    (parsed : Derives cfg ρ [.call .SyntaxCharacter []] (part ++ suffix) suffix) :
    ¬Conformance.asciiLetter (spelling part) := by
  have syntaxChar := oneOf (words := SyntaxCharacter) rfl parsed
  rintro ⟨ch,written,letter⟩
  rw [written] at syntaxChar
  simp [SyntaxCharacter] at syntaxChar
  omega

end Escapes

open Escapes

/-- In Unicode mode both the base and Annex B productions reduce to
SyntaxCharacter or slash. Neither alternative admits an ASCII letter. -/
theorem noIdentityLetter {cfg : Config} {r : Rule} {ρ : Env} {part suffix : Stream}
    (rule : r ∈ productions cfg .IdentityEscape)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → ρ p = b)
    (sub : Derivation cfg (productions cfg) ρ r.rhs (part ++ suffix) suffix)
    (mode : ρ .UnicodeMode = true) : ¬Conformance.asciiLetter (spelling part) := by
  have alternatives : r.rhs = [.call .SyntaxCharacter []] ∨ r.rhs = [.chars [47]] := by
    change r ∈ (if cfg.annexB && !cfg.unicodePattern then rulesIdentityEscape_B
      else rulesIdentityEscape) at rule
    split at rule <;> simp only [rulesIdentityEscape_B,rulesIdentityEscape,List.mem_cons,
      List.not_mem_nil,or_false] at rule <;> rcases rule with rfl|rfl|rfl
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
      | exact False.elim (Bool.noConfusion
          (mode.symm.trans (enabled .UnicodeMode false (.head _))))
  rcases alternatives with eq|eq <;> rw [eq] at sub
  · exact noSyntaxLetter ⟨sub⟩
  · rw [chars ⟨sub⟩]
    simp [Conformance.asciiLetter]


namespace Escapes
variable {cfg : Config} {ρ : Env} {part suffix : Stream} {nt : NT}
  {text : List Nat} {words : List (List Nat)} {body : List Atom}

/-- A bare 0 can be a legacy escape only immediately before 8 or 9.
The weaker decimal-suffix consequence already separates it from the
template production. Longer alternatives consume a second digit. -/
def LegacyShape (text : List Nat) (suffix : Stream) : Prop :=
  (∃ d tail, text = d :: tail ∧ [d] ∈ DecimalDigit) ∧
  (text = [48] → ahead [.word DecimalDigit] suffix = true)

theorem singleton_digit (member : text ∈ DecimalDigit) :
    ∃ d, text = [d] := by
  simp only [DecimalDigit,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem nonzero (member : text ∈ DecimalDigit) (nz : text ≠ [48]) :
    LegacyShape text suffix := by
  obtain ⟨d,rfl⟩ := singleton_digit member
  exact ⟨⟨d,[],rfl,member⟩,fun eq => False.elim (nz eq)⟩

theorem atLeastTwo (rows : productions cfg nt = Notation.rows .chars words)
    (digits : ∀ w ∈ words, w ∈ DecimalDigit)
    (parsed : Derives cfg ρ (.call nt [] :: .call .OctalDigit [] :: body)
      (part ++ suffix) suffix) : LegacyShape (spelling part) suffix := by
  obtain ⟨left,right,rfl,head,rest⟩ := splitFirst parsed
  obtain ⟨mid,last,rfl,second,_⟩ := splitFirst rest
  have first := digits _ (oneOf rows head)
  have octal := oneOf (words := OctalDigit) rfl second
  have decimal : ∀ w ∈ OctalDigit, w ∈ DecimalDigit := by decide
  obtain ⟨d,hd⟩ := singleton_digit first
  obtain ⟨e,he⟩ := singleton_digit (decimal _ octal)
  rw [append,append,hd,he]
  exact ⟨⟨d,e :: spelling last,rfl,hd ▸ first⟩,fun bad => by simp at bad⟩

theorem legacy (parsed : Conformance.standardMatch cfg .LegacyOctalEscapeSequence part suffix) :
    LegacyShape (spelling part) suffix := by
  obtain ⟨r,member,_,sub,_⟩ := Notation.row_iff.mp parsed
  change r ∈ rulesLegacyOctalEscapeSequence at member
  simp only [rulesLegacyOctalEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨zero,test⟩ := charsLook sub
    refine ⟨⟨48,[],zero,by decide⟩,fun _ => ?_⟩
    cases suffix with
    | nil => contradiction
    | cons t rest =>
      simp [ahead] at test
      rcases test with ⟨p,hp,eq⟩|⟨p,hp,eq⟩ <;> rw [ahead,hp,List.map_singleton,eq] <;> rfl
  · obtain ⟨mid,head,⟨look⟩⟩ := (Chart.Body.cons_iff _).mp sub
    cases look with
    | look _ tail =>
      cases tail
      have row : productions cfg .NonZeroOctalDigit =
          [⟨[],[.call .OctalDigit []],.exclude [[48]]⟩] := rfl
      obtain ⟨octal,nz⟩ := (Notation.single_row row).mp head
      have decimal : ∀ w ∈ OctalDigit, w ∈ DecimalDigit := by decide
      exact nonzero (decimal _ (oneOf (words := OctalDigit) rfl octal))
        (by simpa [Condition.holds] using nz)
  · exact atLeastTwo (words := [[48],[49],[50],[51]]) rfl (by decide) sub
  · exact atLeastTwo (words := [[52],[53],[54],[55]]) rfl (by decide) sub
  · exact atLeastTwo (words := [[48],[49],[50],[51]]) rfl (by decide) sub

theorem forbidden (bad : Conformance.forbiddenTemplateEscape cfg part suffix) :
    LegacyShape (spelling part) suffix := by
  rcases bad with parsed|parsed
  · exact legacy parsed
  · have member := oneOf (words := [[56],[57]]) rfl parsed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    apply nonzero <;> rcases member with eq|eq <;> rw [eq] <;> decide

theorem noCharacterDigit
    (parsed : Derives cfg ρ [.call .CharacterEscapeSequence []] (part ++ suffix) suffix) :
    ¬LegacyShape (spelling part) suffix := by
  rintro ⟨⟨d,tail,written,digit⟩,_⟩
  obtain ⟨r,mem,_,sub,_⟩ := Notation.row_iff.mp parsed
  change r ∈ rulesCharacterEscapeSequence at mem
  simp [rulesCharacterEscapeSequence] at mem
  rcases mem with rfl|rfl
  · have member := oneOf (words := SingleEscapeCharacter) rfl sub
    rw [written] at member
    simp [SingleEscapeCharacter] at member
    simp [DecimalDigit] at digit
    omega
  · have row : productions cfg .NonEscapeCharacter =
        [⟨[],[.call .SourceCharacter []],.exclude
          ((SingleEscapeCharacter ++ DecimalDigit ++ [[120],[117]]) ++ [[10],[13],[8232],[8233]])⟩] := rfl
    obtain ⟨point,check⟩ := (Notation.single_row row).mp sub
    obtain ⟨n,single⟩ := source point
    obtain ⟨rfl,rfl⟩ := List.cons.inj (written.symm.trans single)
    simp [Condition.holds,single,digit] at check

theorem noPrefixDigit {n : Nat} {rest : List Nat} (nd : [n] ∉ DecimalDigit)
    (parsed : Derives cfg ρ (.chars (n :: rest) :: body) (part ++ suffix) suffix) :
    ¬LegacyShape (spelling part) suffix := by
  obtain ⟨later,written⟩ := startsWith parsed
  rintro ⟨⟨d,tail,eq,digit⟩,_⟩
  exact nd ((List.cons.inj (eq.symm.trans written)).1 ▸ digit)

end Escapes

/-- Every accepted template escape is disjoint from both decimal legacy
languages, at precisely the same stream position and suffix. -/
theorem noTemplateOctal {cfg : Config} {r : Rule} {ρ : Env} {part suffix : Stream}
    (rule : r ∈ productions cfg .TemplateEscapeSequence)
    (sub : Derivation cfg (productions cfg) ρ r.rhs (part ++ suffix) suffix) :
    ¬Conformance.forbiddenTemplateEscape cfg part suffix := by
  intro bad
  have shape := forbidden bad
  change r ∈ rulesTemplateEscapeSequence at rule
  simp [rulesTemplateEscapeSequence] at rule
  rcases rule with rfl|rfl|rfl|rfl
  · exact noCharacterDigit ⟨sub⟩ shape
  · obtain ⟨zero,test⟩ := charsLook ⟨sub⟩
    have yes := shape.2 zero
    simp [yes] at test
  · obtain ⟨r,mem,_,body,_⟩ := Notation.row_iff.mp ⟨sub⟩
    change r ∈ rulesHexEscapeSequence at mem
    simp [rulesHexEscapeSequence] at mem
    subst r
    exact noPrefixDigit (by decide) body shape
  · obtain ⟨r,mem,_,body,_⟩ := Notation.row_iff.mp ⟨sub⟩
    change r ∈ rulesUnicodeEscapeSequence at mem
    simp [rulesUnicodeEscapeSequence] at mem
    rcases mem with rfl|rfl <;> exact noPrefixDigit (by decide) body shape

end Ecma262.Runtime.Installation
