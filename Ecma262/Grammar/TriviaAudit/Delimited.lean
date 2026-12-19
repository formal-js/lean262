module

public import Ecma262.Grammar.TriviaAudit.Slash

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

/-- The two recursive grammar nonterminals remember exactly one bit,
whether the preceding body character was an asterisk. -/
def chars (flat star : Bool) : NT :=
  if flat then
    if star then .SingleLinePostAsteriskCommentChars else .SingleLineDelimitedCommentChars
  else
    if star then .PostAsteriskCommentChars else .MultiLineCommentChars

def other (flat star : Bool) : NT :=
  if flat then
    if star then .SingleLineNotForwardSlashOrAsteriskChar else .SingleLineNotAsteriskChar
  else
    if star then .MultiLineNotForwardSlashOrAsteriskChar else .MultiLineNotAsteriskChar

def Web (c : Config) := (c.annexB && !c.moduleGoal) = true

variable {flat star : Bool}

private theorem nonstar (enabled : flat = true → Web c) :
    lexical c (other flat star) src rest ↔
    ∃ p, src = p :: rest ∧ p ≠ 42 ∧ (star = true → p ≠ 47) ∧ (flat = true → ¬ Line p) := by
  let words := (if star then [[47]] else []) ++ [[42]] ++
    (if flat then [[10],[13],[8232],[8233]] else [])
  have eq : productions c (other flat star) =
      [⟨[],[.call .SourceCharacter []],.exclude words⟩] := by
    cases flat
    · cases star <;> rfl
    · have on := enabled rfl
      rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> cases star <;> first | contradiction | rfl
  rw [exclude eq]
  apply exists_congr; intro q
  have starEq : q.val = 42 ↔ q = 42 := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  have slashEq : q.val = 47 ↔ q = 47 := ⟨fun h => Fin.ext h,fun h => h ▸ rfl⟩
  rw [line_iff]
  cases flat <;> cases star <;> simp [words,starEq,slashEq,and_assoc,and_comm,and_left_comm]

def ValidText (flat star : Bool) : Source → Prop
  | [] => True
  | p::ps => (star = true → p ≠ 47) ∧ (flat = true → ¬ Line p) ∧ ValidText flat (p == 42) ps

private theorem alternatives_chars (enabled : flat = true → Web c) :
    lexical c (chars flat star) src rest ↔
      Reads c [.call (other flat star) [],.opt (.call (chars flat false) [])] src rest ∨
      Reads c [.chars [42],.opt (.call (chars flat true) [])] src rest := by
  apply alternatives
  cases flat
  · cases star <;> rfl
  · have on := enabled rfl
    rcases c with ⟨a,b,_⟩; cases a <;> cases b <;> cases star <;> first | contradiction | rfl

theorem delimited_chars (enabled : flat = true → Web c) :
    Reads c [.opt (.call (chars flat star) [])] src rest ↔
      ∃ text, src = text ++ rest ∧ ValidText flat star text := by
  induction src generalizing star with
  | nil =>
    rw [optional]
    change (_ ∨ lexical c _ _ _) ↔ _
    rw [alternatives_chars enabled]
    constructor
    · rintro (rfl|h|h)
      · exact ⟨[],rfl,trivial⟩
      · obtain ⟨_,sub,_⟩ := (seq _).mp h
        obtain ⟨_,bad,_⟩ := (nonstar enabled).mp sub
        contradiction
      · obtain ⟨_,sub,_⟩ := (seq _).mp h
        have bad := (fixed [42]).mp sub; contradiction
    · rintro ⟨_|⟨_,_⟩,eq,_⟩ <;> first | contradiction | exact .inl eq
  | cons p src ih =>
    rw [optional]
    change (_ ∨ lexical c _ _ _) ↔ _
    rw [alternatives_chars enabled]
    constructor
    · rintro (eq|h|h)
      · exact ⟨[],eq,trivial⟩
      · obtain ⟨_,sub,more⟩ := (seq _).mp h
        obtain ⟨_,eq,ne,slash,clean⟩ := (nonstar enabled).mp sub
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨text,rfl,tail⟩ := (ih (star := false)).mp more
        exact ⟨_::text,rfl,slash,clean,by simpa [show (p == 42) = false by exact beq_eq_false_iff_ne.mpr ne] using tail⟩
      · obtain ⟨_,sub,more⟩ := (seq _).mp h
        obtain ⟨rfl,rfl⟩ := List.cons.inj ((fixed [42]).mp sub)
        obtain ⟨text,rfl,tail⟩ := (ih (star := true)).mp more
        exact ⟨42::text,rfl,fun _ => by decide,fun _ => by decide,tail⟩
    · rintro ⟨_|⟨q,text⟩,eq,clean⟩
      · exact .inl eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨slash,off,h⟩ := clean
      by_cases equal : p = 42
      · subst p
        exact .inr (.inr ((seq _).mpr ⟨_,(fixed [42]).mpr rfl,(ih (star := true)).mpr ⟨_,rfl,h⟩⟩))
      · exact .inr (.inl ((seq _).mpr ⟨_,(nonstar enabled).mpr ⟨_,rfl,equal,slash,off⟩,
          (ih (star := false)).mpr ⟨_,rfl,by simpa [show (p == 42) = false by exact beq_eq_false_iff_ne.mpr equal] using h⟩⟩))

end Ecma262.Grammar.TriviaAudit
