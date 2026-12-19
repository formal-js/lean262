module

public import Ecma262.Grammar.LexicalAudit
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierNames
open LexicalAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- An escaped character contributes its hexadecimal MV before the
separate IdentifierStartChar or IdentifierPartChar early error check.
The spelling includes the reverse solidus, but the MV does not. -/
inductive Letter (c : Config) (start : Bool) : List Nat → CodePoint → Prop where
  | direct (allowed : lexical c (charGoal start) [p] []) : Letter c start [p.val] p
  | escape (matched : lexical c .UnicodeEscapeSequence (chunk ++ suffix) suffix)
      (form : chunk.map Fin.val = 117 :: ds ∧ ds.length = 4 ∨
        chunk.map Fin.val = 117 :: 123 :: (ds ++ [125]))
      (decoded : unicodeEscape (chunk.map Fin.val) = some p)
      (mv : p.val = numeralValue 16 ds) : Letter c start (92 :: chunk.map Fin.val) p

/-- IdentifierCodePoints on the left-recursive productions, including
the code point of an escape that will subsequently be rejected. -/
inductive Decodes (c : Config) : Node → Source → Prop where
  | first (one : Letter c true (spelling ts) p) :
      Decodes c (.production .IdentifierName span env [.production .IdentifierStart ts ρ kids]) [p]
  | more (prior : Decodes c n ps) (one : Letter c false (spelling ts) p) :
      Decodes c (.production .IdentifierName span env [n,.production .IdentifierPart ts ρ kids])
        (ps ++ [p])

variable {c : Config} {src rest part : Stream} {env : Env} {start : Bool} {p : CodePoint}
    {r : Rule}

theorem Letter.point (letter : Letter c start text p) : identifierCodePoint text = some p := by
  cases letter with
  | direct => simp [identifierCodePoint,asPoint,p.isLt]
  | @escape chunk suffix ds point _ form decoded _ =>
    have ne : chunk.map Fin.val ≠ [] := by rcases form with h|h <;> simp [h]
    cases eq : chunk.map Fin.val with
    | nil => contradiction
    | cons x xs => rw [eq] at decoded; exact decoded

private theorem unicode_char {nt : NT} {k : Class}
    (row : productions c nt = [⟨[],[.char k],.always⟩])
    (h : Derives c env [.call nt []] (part ++ rest) rest) :
    ∃ q : CodePoint, spelling part = [q.val] ∧ k.accepts q := by
  obtain ⟨d⟩ := ((Notation.single_row row).mp h).1
  generalize eq : part ++ rest = input' at d
  cases d with
  | @char _ _ _ _ _ q ok done =>
    cases done
    have : part = [⟨[q],false,[]⟩] := List.append_cancel_right eq
    exact ⟨q,by rw [this]; rfl,ok⟩

private theorem chars (n : CodePoint)
    (h : Derives c env [.chars [n.val]] (part ++ rest) rest) :
    spelling part = [n.val] := by
  obtain ⟨xs,eq,spelled⟩ := Notation.chars_iff.mp h
  rw [List.append_cancel_right eq,Notation.spelling_input,spelled]

private theorem direct_letter
    (h : Derives c env [.call (charGoal start) []] (part ++ rest) rest) :
    ∃ p, Letter c start (spelling part) p := by
  obtain ⟨r,mem,_,sub,_⟩ := Notation.row_iff.mp h
  suffices ∃ p : CodePoint, spelling part = [p.val] ∧ identifierCharAllowed start p by
    obtain ⟨p,eq,ok⟩ := this
    rw [eq]
    exact ⟨p,.direct (allowed_char c [] ok)⟩
  cases start with
  | true =>
    change r ∈ rulesIdentifierStartChar at mem
    simp only [rulesIdentifierStartChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · obtain ⟨q,eq,ok⟩ := unicode_char (nt := .UnicodeIDStart) (k := .idStart) rfl sub
      exact ⟨q,eq,Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr ok)))⟩
    · exact ⟨36,chars 36 sub,rfl⟩
    · exact ⟨95,chars 95 sub,rfl⟩
  | false =>
    change r ∈ rulesIdentifierPartChar at mem
    simp only [rulesIdentifierPartChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · obtain ⟨q,eq,ok⟩ := unicode_char (nt := .UnicodeIDContinue) (k := .idContinue) rfl sub
      exact ⟨q,eq,Bool.or_eq_true_iff.mpr (.inr ok)⟩
    · exact ⟨36,chars 36 sub,rfl⟩

private def Input (ts : Stream) := ∃ ps, input ps = ts

private theorem Input.split (h : Input (part ++ rest)) : Input part ∧ Input rest := by
  obtain ⟨ps,eq⟩ := h
  obtain ⟨xs,ys,_,l,r⟩ := List.map_eq_append_iff.mp eq
  exact ⟨⟨xs,l⟩,⟨ys,r⟩⟩

private theorem escaped_letter
    (h : Derives c env [.chars [92],.call .UnicodeEscapeSequence []] (part ++ rest) rest)
    (wf : Input (part ++ rest)) (start : Bool) :
    ∃ p, Letter c start (spelling part) p := by
  obtain ⟨mid,slash,more⟩ := (Chart.Body.cons_iff _).mp h
  obtain ⟨sub,rfl⟩ := more.elim (fun d => d.suffix)
  obtain ⟨xs,eq,ch⟩ := Notation.chars_iff.mp slash
  rw [←List.append_assoc] at eq
  have partEq := List.append_cancel_right eq
  rw [partEq,List.append_assoc] at wf
  obtain ⟨⟨chunk,rfl⟩,⟨suffix,rfl⟩⟩ := wf.split.2.split
  have lex : lexical c .UnicodeEscapeSequence (chunk ++ suffix) suffix := by
    unfold lexical
    rw [show input (chunk ++ suffix) = input chunk ++ input suffix from List.map_append]
    exact Notation.call_change (ρ := env) (args := []) rfl more
  obtain ⟨ds,q,form,decoded,mv⟩ := unicodeEscape_value lex rfl
  rw [partEq,show spelling (input xs ++ input chunk) = spelling (input xs) ++ spelling (input chunk)
    from List.flatMap_append,Notation.spelling_input,Notation.spelling_input,ch]
  exact ⟨q,.escape lex form decoded mv⟩

private theorem letter (start : Bool)
    (row : r ∈ productions c (if start then .IdentifierStart else .IdentifierPart))
    (sub : Derivation c (productions c) env r.rhs (part ++ rest) rest)
    (wf : Input (part ++ rest)) : ∃ p, Letter c start (spelling part) p := by
  have forms : r.rhs = [.call (charGoal start) []] ∨
      r.rhs = [.chars [92],.call .UnicodeEscapeSequence []] := by
    cases start
    · change r ∈ rulesIdentifierPart at row
      simp only [rulesIdentifierPart,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · change r ∈ rulesIdentifierStart at row
      simp only [rulesIdentifierStart,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
  have h : Derives c env r.rhs (part ++ rest) rest := ⟨sub⟩
  rcases forms with direct|escape
  · rw [direct] at h
    exact direct_letter h
  · rw [escape] at h
    exact escaped_letter h wf start

private theorem deriveName {c : Config} {env : Env} {r : Rule} {src rest : Stream}
    (rule : r ∈ productions c .IdentifierName)
    (d : Derivation c (productions c) env r.rhs src rest) (wf : Input src)
    (span : Stream) (ρ : Env) : ∃ ps, Decodes c (.production .IdentifierName span ρ d.forest) ps := by
  generalize eq : sizeOf d = n
  induction n using Nat.strongRecOn generalizing env r src rest span ρ with
  | ind n ih =>
    change r ∈ rulesIdentifierName at rule
    simp only [rulesIdentifierName,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · cases d with
      | call row _ sub _ done =>
        cases done
        obtain ⟨p,h⟩ := letter true row sub wf
        exact ⟨_,.first h⟩
    · cases d with
      | @call _ _ _ _ first _ _ _ row _ left _ next =>
        obtain ⟨ps,prior⟩ := ih (sizeOf left) (by subst n; simp; omega)
          row left wf first (fun _ => false) rfl
        cases next with
        | call last _ right _ done =>
          cases done
          obtain ⟨p,h⟩ := letter false last right wf.split.2
          exact ⟨_,.more prior h⟩

theorem decoded (d : Parse c .IdentifierName [] (input xs)) :
    ∃ ps, Decodes c (root d) ps := by
  suffices ∀ {ts}, Input ts → ∀ d : Parse c .IdentifierName [] ts, ∃ ps, Decodes c (root d) ps
      from this ⟨xs,rfl⟩ d
  intro ts wf tree
  cases tree with
  | call row _ sub _ done =>
    cases done
    exact deriveName row sub wf _ _

end Ecma262.Grammar.IdentifierNames
