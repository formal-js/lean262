module

public import Ecma262.RegExp.Reader.Escape.LeafUnicode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {ρ : Env} {ts rest part : Grammar.Stream} {r : Rule} {nt : NT}

private def singleton (r : Rule) := match r.rhs with
  | [.chars [_]] => true
  | _ => false

private theorem one (known : nt = .SyntaxCharacter ∨ nt = .ControlEscape ∨ nt = .AsciiLetter)
    (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs (part ++ rest) rest) :
    ∃ p : CodePoint, spelling part = [p.val] := by
  have all : (productions c nt).all singleton = true := by rcases known with rfl|rfl|rfl <;> rfl
  have ok := List.all_eq_true.mp all r mem
  unfold singleton at ok
  split at ok <;> try contradiction
  rename_i e
  rw [e] at d
  rw [←List.append_cancel_right d.forest_span]
  generalize part ++ rest = start at d
  cases d with
  | @chars _ _ _ _ _ ps read next =>
    cases next
    simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Node.span,AnnexAudit.Priority.spelled]
    have size : ps.length = 1 := by rw [← List.length_map (f := Fin.val),read];rfl
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp size
    exact ⟨p,rfl⟩

private theorem ident (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c .IdentityEscape) (d : Chart.D c ρ r.rhs (part ++ rest) rest) :
    ∃ p : CodePoint, spelling part = [p.val] := by
  rw [UnicodeDisplay.main_rules main (by decide)] at mem
  change _ ∈ rulesIdentityEscape at mem
  rw [←List.append_cancel_right d.forest_span]
  generalize part ++ rest = start at d
  simp only [rulesIdentityEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · cases d with
    | call mem _ sub _ tail =>
      cases tail
      simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span]
      exact one (.inl rfl) mem sub
  · cases d with
    | chars read tail =>
      cases tail
      simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span,
        AnnexAudit.Priority.spelled,read]
      exact ⟨47,rfl⟩
  · cases d with
    | call mem _ sub _ tail =>
      cases tail
      change _ ∈ rulesSourceCharacter at mem
      cases List.mem_singleton.mp mem
      obtain ⟨p,e⟩ := Inverse.source sub
      have span := List.append_cancel_right sub.forest_span
      rw [e,List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span] at span
      simp only [Derivation.forest,List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      rw [← span,AnnexAudit.Priority.spelled]
      exact ⟨p,rfl⟩

private def oneValue (xs : List Nat) : Option Nat := do
  let [p] := xs | none
  return p

private theorem control (p : CodePoint) : characterEscape p.val < 1114112 := by
  unfold characterEscape
  split <;> first | decide | exact p.isLt

private theorem pair_hex (mem : r ∈ productions c .HexEscapeSequence)
    (d : Chart.D c ρ r.rhs (part ++ rest) rest) (sep : ρ .Sep = false) :
    ∃ p : CodePoint, readHex (spelling part).tail = some p.val := by
  change _ ∈ rulesHexEscapeSequence at mem
  cases List.mem_singleton.mp mem
  rw [←List.append_cancel_right d.forest_span]
  generalize part ++ rest = start at d
  cases d with
  | chars read next =>
    obtain ⟨hex,_,fixed⟩ := sequence next rfl sep
    have len : (spelling (next.forest.flatMap Node.span)).length = 2 := fixed rfl
    rw [Derivation.forest,List.flatMap_cons,Node.span,sp,AnnexAudit.Priority.spelled,read]
    exact ⟨⟨_,Nat.lt_trans (hex.bound (by omega)) (by decide)⟩,
      hex.read (by intro e;rw [e] at len;contradiction)⟩



/-- Total CharacterValue on all generated main CharacterEscape forms.
No early-error hypothesis or restriction on surrogate code points. -/
theorem character (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c .CharacterEscape)
    (d : Chart.D c ρ r.rhs ts rest) :
    Decoded (.production .CharacterEscape part ρ d.forest) := by
  rw [UnicodeDisplay.main_rules main (by decide)] at mem
  change _ ∈ rulesCharacterEscape at mem
  simp only [rulesCharacterEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases d with
    | @call _ _ _ _ word _ _ _ mem _ sub _ tail =>
      cases tail
      obtain ⟨p,h⟩ := one (.inr (.inl rfl)) mem sub
      refine ⟨⟨_,control p⟩,?_⟩
      change (oneValue (spelling word)).bind (fun n => some (characterEscape n)) = _
      rw [h];rfl
  · cases d with
    | chars _ next =>
      cases next with
      | @call _ _ _ _ word _ _ _ mem _ sub _ tail =>
        cases tail
        obtain ⟨p,h⟩ := one (.inr (.inr rfl)) mem sub
        refine ⟨⟨p.val % 32,by omega⟩,?_⟩
        change (oneValue (spelling word)).bind (fun n => some (n % 32)) = _
        rw [h];rfl
  · cases d with
    | chars _ next =>
      cases next with
      | look _ tail => cases tail;exact ⟨0,rfl⟩
  · cases d with
    | call mem _ sub _ tail =>
      cases tail
      exact pair_hex mem sub rfl
  · cases d with
    | call mem _ sub _ tail =>
      cases tail
      exact unicode mem sub
  · cases d with
    | @call _ _ _ _ word _ _ _ mem _ sub _ tail =>
      cases tail
      obtain ⟨p,h⟩ := ident main mem sub
      refine ⟨p,?_⟩
      change oneValue (spelling word) = _
      rw [h];rfl

theorem character_match {m : Mode} {dir : Direction}
    (u : hasEitherUnicodeFlag m = true) (r : Record m) {n : Node} (ok : Decoded n) :
    ((characterValue n).bind (characterMatcher (d := dir) r)).isSome = true := by
  obtain ⟨p,h⟩ := ok
  have size : p.val < (if m == .bmp then 65536 else 1114112) := by
    cases m <;> first | contradiction | exact p.isLt
  rw [h,Option.bind_some,characterMatcher,dite_eq_left size];rfl

end Ecma262.RegExp.Reader.Leaf
