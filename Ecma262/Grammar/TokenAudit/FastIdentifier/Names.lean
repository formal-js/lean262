module

public import Ecma262.Grammar.TokenAudit.FastIdentifier.First

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.RawName
open LexicalAudit
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

theorem keep (ok : identifierCharAllowed true p) : ¬trivia c (p::tail) rest := by
  rintro (h|h|h|h|h) <;> exact ParseFailure.Closed.noLexical (closed c ok) (by decide) h

theorem only (ok : identifierCharAllowed true p) :
    lexical c g.nt (p :: tail) rest ↔ lexical c .IdentifierName (p :: tail) rest := by
  rw [token_iff (keep ok)]
  constructor
  · rintro ⟨n,m,h⟩
    rcases List.mem_append.mp m with a|b
    · simp only [common,List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact h | exact (ParseFailure.Closed.noLexical (closed c ok) (by decide) h).elim
    · have all : ∀ goal : Goal, (extra goal).all others.contains = true := by
        intro goal; cases goal <;> rfl
      exact (ParseFailure.Closed.noLexical (closed c ok)
        (List.contains_iff_mem.mp (List.all_eq_true.mp (all _) n b)) h).elim
  · intro h
    exact ⟨.IdentifierName,List.mem_append.mpr (.inl (.head _)),h⟩

def letter (b : Bool) : NT := if b then .IdentifierStart else .IdentifierPart

theorem letter_iff (b : Bool) : lexical c (letter b) src rest ↔
    lexical c (charGoal b) src rest ∨
      Reads c [.chars [92],.call .UnicodeEscapeSequence []] src rest :=
  TriviaAudit.alternatives (body := [.call (charGoal b) []]) (by cases b <;> rfl)

theorem name_iff : lexical c .IdentifierName src rest ↔ lexical c .IdentifierStart src rest ∨
    ∃ mid, lexical c .IdentifierName src mid ∧ lexical c .IdentifierPart mid rest := by
  rw [TriviaAudit.alternatives (body := [.call .IdentifierStart []])
    (other := [.call .IdentifierName [],.call .IdentifierPart []]) rfl,seq (.call .IdentifierName [])]
  rfl

theorem raw (b : Bool) (no : p ≠ 92) :
    lexical c (letter b) (p::tail) rest ↔ identifierCharAllowed b p ∧ rest = tail := by
  rw [letter_iff,char_iff]
  refine ⟨?_,Or.inl⟩
  rintro (h|h)
  · exact h
  exfalso
  obtain ⟨mid,lead,_⟩ := (seq _).mp h
  exact no (List.cons.inj ((TriviaAudit.fixed [92]).mp lead)).1

theorem no_escape {b : Bool} (yes : identifierCharAllowed b p) : p ≠ 92 := by
  rintro rfl
  cases b <;> contradiction

theorem part_smaller (h : lexical c .IdentifierPart src rest) : rest.length < src.length := by
  rcases (letter_iff false).mp h with simple|esc
  · cases src with
    | cons x xs =>
      obtain ⟨_,rfl⟩ := (char_iff _ _ _ _ _).mp simple
      exact Nat.lt_succ_self _
    | nil =>
      change lexical c .IdentifierPartChar [] rest at simple
      rcases (TriviaAudit.alternatives (body := [.call .UnicodeIDContinue []])
        (other := [.chars [36]]) rfl).mp simple with id|dollar
      · obtain ⟨d⟩ := (TriviaAudit.singleton (nt := .UnicodeIDContinue)
          (body := [.char .idContinue]) rfl).mp id
        change Derivation _ _ _ _ [] _ at d
        cases d
      · cases (TriviaAudit.fixed [36]).mp dollar
  · obtain ⟨mid,lead,more⟩ := (seq _).mp esc
    obtain rfl := (TriviaAudit.fixed [92]).mp lead
    obtain ⟨chunk,rfl⟩ := suffix more
    simp; omega

/-- Forward view of a left-recursive IdentifierName. Each edge denotes
one complete IdentifierPart, including every permitted escaped spelling. -/
inductive Trail (c : Config) : Source → Source → Prop where
  | stop {x} : Trail c x x
  | more {x y z} : lexical c .IdentifierPart x y → Trail c y z → Trail c x z

theorem Trail.snoc (t : Trail c src tail) (part : lexical c .IdentifierPart tail rest) :
    Trail c src rest := by
  induction t with
  | stop => exact .more part .stop
  | more h _ ih => exact .more h (ih part)

theorem Trail.attach (t : Trail c tail rest) (start : lexical c .IdentifierName src tail) :
    lexical c .IdentifierName src rest := by
  induction t with
  | stop => exact start
  | more h _ ih => exact ih (name_iff.mpr (.inr ⟨_,start,h⟩))

theorem chain (h : lexical c .IdentifierName src rest) :
    ∃ mid, lexical c .IdentifierStart src mid ∧ Trail c mid rest := by
  generalize eq : src.length - rest.length = n
  induction n using Nat.strongRecOn generalizing rest with
  | ind n ih =>
    rcases name_iff.mp h with first|⟨mid,earlier,one⟩
    · exact ⟨_,first,.stop⟩
    · have lt : src.length - mid.length < n := by
        have len := part_smaller one
        obtain ⟨xs,eq'⟩ := suffix earlier
        rw [eq',List.length_append] at eq ⊢
        omega
      obtain ⟨_,first,t⟩ := ih _ lt earlier rfl
      exact ⟨_,first,t.snoc one⟩

def Clean (chunk : Source) : Prop := ∀ p ∈ chunk, identifierCharAllowed false p = true

def Boundary : Source → Prop
  | [] => True
  | x::_ => x ≠ 92 ∧ identifierCharAllowed false x = false

theorem trail (ok : Clean chunk) : Trail c (chunk ++ rest) rest := by
  induction chunk with
  | nil => exact .stop
  | cons x xs ih =>
    exact .more ((letter_iff false).mpr (.inl (allowed_char c _ (ok _ (.head _)))))
      (ih (fun _ h => ok _ (.tail x h)))

theorem bound {other : Source} (ok : Clean chunk) (endPos : Boundary rest)
    (t : Trail c (chunk ++ rest) other) : rest.length ≤ other.length := by
  induction chunk generalizing other with
  | nil =>
    change Trail c rest other at t
    cases t with
    | stop => exact Nat.le_refl _
    | more one _ =>
      cases rest with
      | nil => exact False.elim (Nat.not_lt_zero _ (part_smaller one))
      | cons p ps =>
        have yes := ((raw false endPos.1).mp one).1
        exact False.elim (Bool.false_ne_true (endPos.2.symm.trans yes))
  | cons x xs ih =>
    cases t with
    | stop => simp; omega
    | more one t =>
      obtain ⟨_,rfl⟩ := (raw false (no_escape (ok _ (.head _)))).mp one
      exact ih (fun _ h => ok _ (.tail x h)) t

theorem recognized (start : identifierCharAllowed true p) (ok : Clean chunk) :
    lexical c .IdentifierName (p::(chunk ++ rest)) rest :=
  (trail ok).attach (name_iff.mpr (.inl (identifier_start _ _ start)))

theorem maximal (start : identifierCharAllowed true p) (ok : Clean chunk)
    (endPos : Boundary rest) {other : Source}
    (h : lexical c .IdentifierName (p::(chunk ++ rest)) other) :
    rest.length ≤ other.length := by
  obtain ⟨_,first,t⟩ := chain h
  obtain ⟨_,rfl⟩ := (raw true (no_escape start)).mp first
  exact bound ok endPos t

theorem longest (start : identifierCharAllowed true p) (ok : Clean chunk)
    (endPos : Boundary rest) :
    Longest c g (p::(chunk ++ rest)) (p::chunk) rest := by
  exact ⟨rfl,List.cons_ne_nil _ _,(only start).mpr (recognized start ok),
    fun _ h => maximal start ok endPos ((only start).mp h),
    fun number => False.elim (ParseFailure.Closed.noLexical (closed c start) (by decide) number)⟩

end Ecma262.Grammar.TokenAudit.RawName
