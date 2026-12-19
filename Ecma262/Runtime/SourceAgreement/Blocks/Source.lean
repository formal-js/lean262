module

public import Ecma262.Runtime.SourceAgreement.Blocks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Blocks
open Grammar ASI LexicalAudit SourceCode SourceRejection

/-- Punctuation, all four line terminators, and WhiteSpace. -/
def alphabet : List Nat :=
  [59,123,125,9,10,11,12,13,32,160,5760,8192,8193,8194,8195,8196,8197,8198,8199,
   8200,8201,8202,8232,8233,8239,8287,12288,65279]

def Within (src : Source) : Prop := ∀ p ∈ src, p.val ∈ alphabet

def permitted (ts : Stream) : Prop := ∀ t ∈ ts, Within t.text

private theorem after (d : Derivation c g ρ body ts rest) (ok : permitted ts) :
    permitted rest := by
  obtain ⟨head,eq⟩ := d.suffix
  rw [eq] at ok
  exact fun t m => ok t (List.mem_append_right head m)

private def missing : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,
   .NoSubstitutionTemplate,.NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NullLiteral,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,
   .RegularExpressionLiteral,.StringLiteral,.TemplateHead,.TemplateMiddle,
   .TemplateTail,.UnicodeIDStart]

private def blocked : Atom → Bool
  | .call nt _ => missing.contains nt
  | .chars text => !(text.all alphabet.contains)
  | .char .idStart => true
  | _ => false

set_option maxRecDepth 8192

private theorem closed (c : Config) :
    missing.all (fun nt => (productions c nt).all fun r => r.rhs.any blocked) = true := by rfl

private theorem noId : alphabet.all (fun n => !ID_Start n) = true := by decide +kernel

private theorem outside (d : Derivation c (productions c) ρ body ts rest)
    (bad : body.any blocked = true) (ok : permitted ts) : False := by
  induction d with
  | done => contradiction
  | @chars text _ _ _ _ ps eq _ more =>
    rcases Bool.or_eq_true_iff.mp bad with head|tail
    · have valid : text.all alphabet.contains = true := by
        rw [←eq]
        apply List.all_eq_true.mpr
        intro x m
        obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
        exact List.contains_iff_mem.mpr (ok _ (List.mem_append_left _ (List.mem_map_of_mem h))
          p (.head _))
      simp only [blocked,valid] at head
      contradiction
    · exact more tail (fun t m => ok t (List.mem_append_right _ m))
  | @char _ _ _ _ k p accepted _ more =>
    rcases Bool.or_eq_true_iff.mp bad with head|tail
    · cases k <;> try contradiction
      have no := List.all_eq_true.mp noId _ (ok _ (.head _) p (.head _))
      change ID_Start p.val = true at accepted
      simp [accepted] at no
    · exact more tail (fun t m => ok t (.tail _ m))
  | call mem _ _ _ _ first more =>
    rcases Bool.or_eq_true_iff.mp bad with head|tail
    · exact first (List.all_eq_true.mp
        (List.all_eq_true.mp (closed c) _ (List.contains_iff_mem.mp head)) _ mem) ok
    · exact more tail (fun t m => ok t (List.mem_append_right _ m))
  | word _ _ ih | token _ _ _ ih =>
    exact ih (Bool.or_eq_true_iff.mp bad |>.resolve_left (by intro h;contradiction))
      (fun t m => ok t (.tail _ m))
  | skip _ ih | look _ _ ih | noLT _ _ ih =>
    exact ih (Bool.or_eq_true_iff.mp bad |>.resolve_left (by intro h;contradiction)) ok
  | take _ ih => exact ih (Bool.or_eq_true_iff.mpr (.inr bad)) ok

private theorem no_token {t : Token} (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input t.text) [])
    (ok : Within t.text) : False := by
  have member : nt ∈ missing := by
    simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at syn
    rcases syn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply outside d (Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr member)))
  intro u h
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h
  intro q m
  cases List.mem_singleton.mp m
  exact ok p mem


private def words : Atom → Bool
  | .word text => !(text.all alphabet.contains) || [[59],[123],[125]].contains text
  | .opt a => words a
  | _ => true

private def verified (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all words

set_option maxHeartbeats 2000000 in
private theorem verify (c : Config) : verified c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem word_rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    r.rhs.all words = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp (verify c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at checks
  exact List.all_eq_true.mp checks _ member

private theorem single {t : Token} (h : t.text.map Fin.val = [n])
    (p : CodePoint) (eq : n = p.val) : t.text = [p] := by
  generalize t.text = ps at *
  rcases ps with _|⟨x,_|⟨y,ys⟩⟩ <;> simp at h
  exact congrArg (fun p => [p]) (Fin.ext (h.trans eq))

private theorem word {t : Token} (ok : Within t.text) (eq : t.text.map Fin.val = text)
    (safe : words (.word text) = true) : t.text = [123] ∨ t.text = [125] ∨ t.text = [59] := by
  have valid : text.all alphabet.contains = true := by
    rw [←eq]
    apply List.all_eq_true.mpr
    intro x m
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mpr (ok p h)
  simp only [words,valid,Bool.not_true,Bool.false_or,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false] at safe
  rcases safe with rfl|rfl|rfl
  · exact .inr (.inr (single eq _ rfl))
  · exact .inl (single eq _ rfl)
  · exact .inr (.inl (single eq _ rfl))

private theorem punctuated (d : Derivation c (productions c) ρ body ts rest)
    (syn : body.all syntaxAtoms = true) (safe : body.all words = true) (ok : permitted ts) :
    punctuation (d.forest.flatMap Node.span) := by
  induction d with
  | done => simp [punctuation,Derivation.forest]
  | word eq _ ih =>
    intro t m
    rcases List.mem_cons.mp m with rfl|h
    · exact word (ok _ (.head _)) eq (Bool.and_eq_true_iff.mp safe).1
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2
      (fun t h => ok t (.tail _ h)) t h
  | char | chars => simp [syntaxAtoms] at syn
  | token sub _ _ _ =>
    exact False.elim (no_token (Bool.and_eq_true_iff.mp syn).1 sub (ok _ (.head _)))
  | take _ ih => exact ih syn safe ok
  | skip _ ih | noLT _ _ ih | look _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 ok
  | call mem _ sub _ _ first second =>
    obtain ⟨symbol,more⟩ := Bool.and_eq_true_iff.mp syn
    have inner := first (Bool.and_eq_true_iff.mp (syntax_rule symbol mem)).1 (word_rule symbol mem) ok
    rw [List.append_cancel_right sub.forest_span] at inner
    intro t m
    rcases List.mem_append.mp m with l|r
    · exact inner t l
    · exact second more (Bool.and_eq_true_iff.mp safe).2 (after sub ok) t r


private theorem augmented_within (steps : Steps c goal args before ts out ms rs)
    (ok : permitted ts) : permitted out := by
  have good : Within semi.text := by
    intro p m
    cases List.mem_singleton.mp m
    exact .head _
  induction steps with
  | finish => exact ok
  | eof =>
    intro t m; cases List.mem_singleton.mp m; exact good
  | copy _ _ next =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok _ (.head _)
    exact next (fun _ h => ok _ (.tail _ h)) t m
  | insert _ _ next =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact good
    rcases List.mem_cons.mp m with rfl|m
    · exact ok _ (.head _)
    exact next (fun _ h => ok _ (.tail _ h)) t m

private theorem original (steps : Steps c goal args before ts out ms rs)
    (ok : punctuation out) : punctuation ts := by
  induction steps with
  | finish => exact ok
  | eof => simp [punctuation]
  | copy _ _ next =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok _ (.head _)
    exact next (fun _ h => ok _ (.tail _ h)) t m
  | insert _ _ next =>
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok _ (.tail _ (.head _))
    exact next (fun _ h => ok _ (.tail _ (.tail _ h))) t m

theorem from_source (syn : syntactic goal = true) (p : Text c goal args src t) (ok : Within src) :
    punctuation t.span := by
  have tokens : permitted t.span := by
    obtain ⟨trailing,eq⟩ := p.reconstruct
    rw [←eq] at ok
    exact fun t m q h => ok q (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨t,m,List.mem_append_right _ h⟩))
  cases p with
  | parsed lex parse steps ref =>
    rw [restored_root parse steps ref] at tokens ⊢
    have h := punctuated parse (by simpa [syntaxAtoms] using syn) rfl (augmented_within steps tokens)
    have eq := parse.forest_span
    rw [List.append_nil] at eq
    rw [eq] at h
    exact original steps h

/-- Every source over this alphabet has at most one syntax tree for
Script, Module or eval. The statement applies also to unbalanced text,
arbitrary nesting depth and all Annex B settings. -/
theorem source_unique {entry : Entry} {f : Features} (ok : Within src)
    (a : Text (entry.config f) entry.goal [] src x) (b : Text (entry.config f) entry.goal [] src y) :
    x = y := by
  have kind : entry.goal = .Script ∨ entry.goal = .Module := by
    cases entry <;> first | exact .inl rfl | exact .inr rfl
  exact unique kind a (from_source (by cases entry <;> rfl) a ok) b

theorem source_agreement (entry : Entry) (f : Features) (ok : Within src) :
    Agreement entry f src := by
  apply unique_agreement
  intro x y a b
  exact source_unique ok a.text b.text

end Ecma262.Runtime.SourceAgreement.Blocks
