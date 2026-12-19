module

public import Ecma262.Grammar.TokenAudit.Identifiers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Keywords are precisely the literal syntactic word terminals that are
also IdentifierNames. All standard productions and both Annex B settings
are covered. BooleanLiteral and NullLiteral have token subparses rather
than literal syntactic terminals. -/

namespace Ecma262.Grammar.TokenAudit

open Notation
variable {c : Config} {src rest : Source} {p : CodePoint}

private def heads : List NT :=
  [.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart]

private def nameStart : List Atom → Bool
  | .chars (n :: _) :: _ => [36,95,92].contains n
  | .char .idStart :: _ => true
  | .call n _ :: _ => heads.contains n
  | _ => false

private theorem start_of_derive (d : Derivation c (productions c) env body ts after) :
    nameStart body → ∀ more, ts = ⟨[p],false,[]⟩ :: more →
      p.val = 92 ∨ identifierCharAllowed true p := by
  induction d with
  | chars eq _ _ =>
    intro ok more h
    subst_vars
    rename_i ps _ _
    cases ps with
    | nil => contradiction
    | cons q qs =>
      change (⟨[q],false,[]⟩ : Token) :: _ = _ at h
      obtain rfl : q = p := by simpa using congrArg (fun t : Token => t.text) (List.cons.inj h).1
      simp [nameStart] at ok
      simp [identifierCharAllowed]
      grind only
  | @char _ _ _ _ k _ accept _ _ =>
    intro ok more h
    simp only [List.cons.injEq,Token.mk.injEq] at h
    obtain ⟨⟨eq,_,_⟩,_⟩ := h
    cases eq.1
    cases k <;> try contradiction
    exact .inr (Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr accept))))
  | call row _ _ _ _ ih _ =>
    intro ok
    have closure : heads.all (fun k => (productions c k).all fun r => nameStart r.rhs) = true := rfl
    have m := List.contains_iff_mem.mp (show heads.contains _ = true from ok)
    exact ih (List.all_eq_true.mp (List.all_eq_true.mp closure _ m) _ row)
  | _ => intro ok; contradiction

theorem start (h : lexical c .IdentifierName (p :: src) rest) :
    p.val = 92 ∨ identifierCharAllowed true p := by
  obtain ⟨d⟩ := h
  exact start_of_derive d rfl (input src) rfl

theorem marks_not_name (m : src.map Fin.val ∈ marks) :
    ¬lexical c .IdentifierName src rest := by
  have closed : marks.all (fun w => match w with
    | [] => false
    | n :: _ => !(n == 92 || n == 36 || n == 95 || ID_Start n)) = true := by decide +kernel
  have no := List.all_eq_true.mp closed _ m
  cases src with
  | nil => contradiction
  | cons p ps =>
    intro h
    have yes := start h
    simp [identifierCharAllowed] at yes no
    grind only

theorem keyword_iff :
    src.map Fin.val ∈ keywords ↔ lexical c .IdentifierName src [] ∧
      ∃ (cfg : Config) (nt : NT) (r : Rule), family nt = .syntactic ∧
        r ∈ productions cfg nt ∧ src.map Fin.val ∈ literalsOf r := by
  constructor
  · intro h
    obtain ⟨parse,_⟩ := keyword_name (c := c) h
    obtain ⟨nt,r,synt,row,lit⟩ := literal_iff.mpr (.inl h)
    exact ⟨⟨parse⟩,{},nt,r,synt,row,lit⟩
  · rintro ⟨name,_,_,_,_,row,lit⟩
    exact (classify row lit).resolve_right (fun m => marks_not_name m name)

/-- Four reserved spellings do not use literal word terminals. In
particular enum is reserved for future use. -/
theorem reserved_partition {word : List Nat} (reserved : word ∈ ReservedWord) :
    word ∉ keywords ↔ word ∈ literals ["true","false","null","enum"] := by
  have table : ReservedWord.all (fun w =>
    (!keywords.contains w) == (literals ["true","false","null","enum"]).contains w) = true := by
    decide +kernel
  have h := Bool.eq_iff_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp table word reserved))
  simpa using h


def referencesIdentifier : Atom → Bool
  | .call .Identifier _ | .token .Identifier _ => true
  | .opt x => referencesIdentifier x
  | _ => false

def directUse : List Atom → Bool
  | [.call .Identifier []] => true
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- These three roles exhaust the generated grammar's uses of Identifier.
The primary checks therefore cover every place that consumes that
nonterminal, including both Annex B variants and optional atoms. -/
theorem all_roles {nt : NT} {r : Rule} (row : r ∈ productions c nt)
    (use : r.rhs.any referencesIdentifier) : nt ∈ roles ∧ r.rhs = [.call .Identifier []] := by
  have ok : (List.range (NT.ClassControlLetter.ctorIdx + 1)).all (fun i =>
      let k := NT.ofNat i
      (variants k).all (fun r => !r.rhs.any referencesIdentifier ||
        (roles.contains k && directUse r.rhs))) = true := by decide +kernel
  have len : nt.ctorIdx < NT.ClassControlLetter.ctorIdx + 1 := by cases nt <;> decide
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  have rows := List.all_eq_true.mp ok _ (List.mem_range.mpr len)
  rw [eq] at rows
  have correct := List.all_eq_true.mp rows _ (variant row)
  simp [use] at correct
  refine ⟨correct.1,?_⟩
  have h := correct.2
  unfold directUse at h
  split at h <;> first | assumption | contradiction

/-- The literal keywords whose syntactic treatment goes through
NullLiteral and BooleanLiteral have exact, unescaped token spellings. -/
theorem literal_names :
    (lexical c .NullLiteral src [] ∨ lexical c .BooleanLiteral src []) ↔
      src.map Fin.val ∈ literals ["null","true","false"] := by
  rw [fixed (table := [[110,117,108,108]]) rfl,
    fixed (table := [[116,114,117,101],[102,97,108,115,101]]) rfl]
  change _ ↔ _ ∈ [[110,117,108,108],[116,114,117,101],[102,97,108,115,101]]
  simp

theorem no_escaped_literal (esc : 92 ∈ src.map Fin.val) :
    ¬(lexical c .NullLiteral src [] ∨ lexical c .BooleanLiteral src []) := by
  intro h
  have all : (literals ["null","true","false"]).all ReservedWord.contains = true := by decide
  exact escaped_not_reserved (c := c) esc (reserved_iff.mpr
    (List.contains_iff_mem.mp (List.all_eq_true.mp all _ (literal_names.mp h))))

end Ecma262.Grammar.TokenAudit
