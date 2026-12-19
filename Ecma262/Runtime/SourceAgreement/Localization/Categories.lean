module

public import Ecma262.Runtime.SourceAgreement.Localization.Separator

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Categories
open Grammar LexicalAudit Nesting

/-- Distinguish words, reserved names, and the lexical domains needed
for alternatives in the syntax grammar. Punctuation that can also start
a literal, such as a slash, is conservatively grouped with the literal. -/
inductive Kind
  | ordinary | number | quoted | privateName | regexp
  | templateHead | templateMiddle | templateTail | noSubstitution
  | exact (word : List Nat)
  deriving DecidableEq

private def significant : List CodePoint :=
  [33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,
   58,59,60,61,62,63,64,91,93,94,96,123,124,125,126]

private def digits : List Nat := [46,48,49,50,51,52,53,54,55,56,57]

private def nameKind (w : List Nat) : Kind :=
  if ReservedWord.contains w then .exact w else .ordinary

def kind (w : List Nat) : Kind :=
  match w with
  | [] => nameKind w
  | p :: _ =>
    if !(significant.map Fin.val).contains p then nameKind w else
    if digits.contains p then .number else
    if p = 34 ∨ p = 39 then .quoted else
    if p = 35 then .privateName else
    if p = 47 then .regexp else
    if p = 96 then (if (physical w).1 = 1 then .templateHead else .noSubstitution) else
    if p = 125 then (if (physical w).1 = 0 then .templateMiddle else .templateTail) else
    .exact w

def possibilities : NT → List Kind
  | .IdentifierName => .ordinary :: ReservedWord.map .exact
  | .PrivateIdentifier => [.privateName]
  | .NumericLiteral => [.number]
  | .StringLiteral => [.quoted]
  | .RegularExpressionLiteral => [.regexp]
  | .BooleanLiteral => [.exact [116,114,117,101],.exact [102,97,108,115,101]]
  | .NullLiteral => [.exact [110,117,108,108]]
  | .TemplateHead => [.templateHead]
  | .TemplateMiddle => [.templateMiddle]
  | .TemplateTail => [.templateTail]
  | .NoSubstitutionTemplate => [.noSubstitution]
  | _ => []

private def excluded : List NT :=
  [.IdentifierName,.IdentifierStart,.IdentifierStartChar,.UnicodeIDStart]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
private theorem closed (c : Config) :
    significant.all (ParseFailure.Closed c excluded) = true := by rfl

theorem name (d : Parse c .IdentifierName [] (input ps)) :
    kind (ps.map Fin.val) = nameKind (ps.map Fin.val) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have no : (significant.map Fin.val).contains p.val = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨q,m,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      have same : q = p := Fin.ext eq
      subst q
      exact ParseFailure.Closed.noStart (List.all_eq_true.mp (closed c) _ m) d rfl
        (t := ⟨[p],false,[]⟩) (tail := input ps) (suffix := []) rfl rfl
    simp only [List.map_cons,kind,no,Bool.not_false,ite_true]

private def starts (nts : List NT) (codes : List Nat) : List Atom → Bool
  | .call nt _ :: _ => nts.contains nt
  | .chars (p :: _) :: _ => codes.contains p
  | _ => false

private def initial (c : Config) (nts : List NT) (codes : List Nat) :=
  nts.all fun nt => (productions c nt).all fun r => starts nts codes r.rhs

private theorem first (d : Derivation c (productions c) env body ts rest)
    (closed : initial c nts codes = true) (yes : starts nts codes body = true) :
    ∃ p : CodePoint, p.val ∈ codes ∧ ∃ tail, ts = ⟨[p],false,[]⟩ :: tail := by
  induction d with
  | @chars _ _ _ _ _ ps h _ _ =>
    subst_vars
    cases ps with
    | nil => contradiction
    | cons p ps => exact ⟨p,List.contains_iff_mem.mp yes,_,rfl⟩
  | call m _ _ _ _ ih _ =>
    exact ih (List.all_eq_true.mp (List.all_eq_true.mp closed _ (List.contains_iff_mem.mp yes)) _ m)
  | _ => contradiction

private def numeric : List NT :=
  [.BinaryIntegerLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,.DecimalIntegerLiteral,
   .DecimalLiteral,.HexIntegerLiteral,.LegacyOctalIntegerLiteral,.NonDecimalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.NonZeroDigit,.NumericLiteral,.OctalIntegerLiteral]

private theorem number (c : Config) : initial c numeric digits := by rfl


private theorem beginning (d : Parse c nt [] (input ps))
    (h : initial c nts codes = true) (mem : nts.contains nt = true) :
    ∃ p ∈ codes, ∃ tail, ps.map Fin.val = p :: tail := by
  obtain ⟨p,m,_,eq⟩ := first d h mem
  cases ps with
  | nil => contradiction
  | cons q qs =>
    have same : q = p := (List.cons.inj (Token.mk.inj (List.cons.inj eq).1).1).1
    subst q
    exact ⟨_,m,_,rfl⟩

private theorem literal (d : Parse c nt [] (input ps))
    (yes : ∀ r ∈ productions c nt, ∃ text, r.rhs = [.chars text] ∧ kind text ∈ possibilities nt) :
    kind (ps.map Fin.val) ∈ possibilities nt := by
  generalize eq : input ps = ts at d
  cases d with
  | call m _ sub _ next =>
    cases next
    obtain ⟨text,row,ok⟩ := yes _ m
    rw [row] at sub
    have h : Lexical.Matched c Lexical.clear [.chars text] (input ps) sub.forest := by
      generalize hk : sub.forest = ys
      rw [eq,List.append_nil]
      exact ⟨[],sub,hk⟩
    have e := h.literal.2
    rw [Notation.spelling_input] at e
    rwa [e]

theorem member (cat : TokenCategory nt) (d : Parse c nt [] (input ps)) :
    kind (ps.map Fin.val) ∈ possibilities nt := by
  simp only [TokenCategory,List.mem_cons,List.not_mem_nil,or_false] at cat
  rcases cat with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [name d,nameKind]
    split
    · rename_i h
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp h,rfl⟩))
    · exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.PrivateIdentifier]) (codes := [35]) rfl rfl
    cases List.mem_singleton.mp m
    rw [eq]
    exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (number c) rfl
    rw [eq]
    simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.StringLiteral]) (codes := [34,39]) rfl rfl
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.RegularExpressionLiteral]) (codes := [47]) rfl rfl
    cases List.mem_singleton.mp m
    rw [eq]
    exact .head _
  · refine literal d ?_
    intro r m
    change r ∈ rulesBooleanLiteral at m
    simp only [rulesBooleanLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨_,rfl,.head _⟩
    · exact ⟨_,rfl,.tail _ (.head _)⟩
  · refine literal d ?_
    intro r m
    change r ∈ rulesNullLiteral at m
    cases List.mem_singleton.mp m
    exact ⟨_,rfl,.head _⟩
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.TemplateHead]) (codes := [96]) rfl rfl
    have depth := lexical_sound rfl d
    rw [List.mem_singleton] at m
    rw [m] at eq
    rw [eq] at depth ⊢
    rw [kind,depth]
    exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.TemplateMiddle]) (codes := [125]) rfl rfl
    have depth := lexical_sound rfl d
    rw [List.mem_singleton] at m
    rw [m] at eq
    rw [eq] at depth ⊢
    rw [kind,depth]
    exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.TemplateTail]) (codes := [125]) rfl rfl
    have depth := lexical_sound rfl d
    rw [List.mem_singleton] at m
    rw [m] at eq
    rw [eq] at depth ⊢
    rw [kind,depth]
    exact .head _
  · obtain ⟨p,m,_,eq⟩ := beginning d (nts := [.NoSubstitutionTemplate]) (codes := [96]) rfl rfl
    have depth := lexical_sound rfl d
    rw [List.mem_singleton] at m
    rw [m] at eq
    rw [eq] at depth ⊢
    rw [kind,depth]
    exact .head _



theorem identifier (h : Licensed c .Identifier env ts rest xs) :
    ∃ t : Token, ts = [t] ∧ kind (t.text.map Fin.val) = .ordinary := by
  have supplied := Licensed.children rfl h
  obtain ⟨r,m,_,check,d,rfl⟩ := h
  change r ∈ rulesIdentifier at m
  cases List.mem_singleton.mp m
  generalize eq : ts ++ rest = tokens at d
  cases d with
  | @token _ _ _ _ _ _ t lex next =>
    cases next
    have same : ts = [t] := List.append_cancel_right eq
    subst ts
    have no : ReservedWord.contains (t.text.map Fin.val) = false := by
      simpa [Condition.holds,spelling] using check
    refine ⟨_,rfl,?_⟩
    have valid := supplied.head
    change Produced c (.token .IdentifierName t lex.forest) rest at valid
    generalize hk : lex.forest = ys at valid
    cases valid with
    | token _ parsed => rw [name parsed,nameKind,no];rfl

end Ecma262.Runtime.SourceAgreement.Localization.Categories
