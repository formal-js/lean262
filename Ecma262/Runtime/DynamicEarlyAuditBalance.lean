module

public import Ecma262.Runtime.DynamicEarlyAuditBalanceRules
public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Balance
open Grammar LexicalAudit SourceCode
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def sum (k : Pair) (ts : Grammar.Stream) : Int :=
  (ts.map fun t => delta k (t.text.map Fin.val)).sum

variable {k : Pair} {ts us : Grammar.Stream} {t : Token} {x : Int}

theorem cons (k : Pair) (t : Token) (ts : Grammar.Stream) :
    sum k (t :: ts) = delta k (t.text.map Fin.val) + sum k ts := by simp [sum]

theorem append (k : Pair) (ts us : Grammar.Stream) :
    sum k (ts ++ us) = sum k ts + sum k us := by simp [sum]

structure Balanced (k : Pair) (ts : Grammar.Stream) : Prop where
  total : sum k ts = 0
  «prefix» : ∀ left right, ts = left ++ right → 0 ≤ sum k left

private structure From (k : Pair) (x : Int) (ts : Grammar.Stream) : Prop where
  total : x + sum k ts = 0
  «prefix» : ∀ left right, ts = left ++ right → 0 ≤ x + sum k left

private theorem from_zero (h : From k 0 ts) : Balanced k ts :=
  ⟨by simpa using h.total,fun a b eq => by simpa using h.prefix a b eq⟩

private theorem From.cons (hx : 0 ≤ x) (h : From k (x + delta k (t.text.map Fin.val)) ts) :
    From k x (t :: ts) := by
  constructor
  · rw [Balance.cons,←Int.add_assoc]; exact h.total
  rintro (_|⟨l,left⟩) right e
  · simpa [sum] using hx
  obtain ⟨rfl,e'⟩ := List.cons.inj e
  rw [Balance.cons,←Int.add_assoc]
  exact h.prefix _ _ e'

private theorem From.join (hx : 0 ≤ x) (a : Balanced k ts) (b : From k x us) :
    From k x (ts ++ us) := by
  constructor
  · rw [append,a.total,Int.zero_add]; exact b.total
  intro left right eq
  rcases List.append_eq_append_iff.mp eq with ⟨more,rfl,h⟩|⟨more,rfl,h⟩
  · rw [append,a.total,Int.zero_add]
    exact b.prefix _ _ h
  · have ok := a.prefix _ _ rfl
    omega

private theorem derived (d : Derivation c (productions c) env atoms tokens rest)
    (syntaxOk : atoms.all syntaxAtoms) (hx : 0 ≤ x) (h : check k atoms x) :
    From k x (d.forest.flatMap Node.span) := by
  induction d generalizing x with
  | done =>
    have eq : x = 0 := beq_iff_eq.mp h
    subst x
    refine ⟨rfl,?_⟩
    rintro (_|⟨_,_⟩) right e
    · exact Int.le_refl _
    · contradiction
  | char | chars => contradiction
  | @word _ _ _ _ _ t eq _ ih =>
    rw [←eq] at h
    obtain ⟨le,next⟩ := word_check h
    exact .cons hx (ih (Bool.and_eq_true_iff.mp syntaxOk).2 le next)
  | @token _ _ _ _ _ _ t sub _ _ ih =>
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp syntaxOk
    have left := token syn sub k.left (by cases k <;> decide)
    have right := token syn sub k.right (by cases k <;> decide)
    refine From.cons hx ?_
    simp only [delta,left,right,ite_false,Int.add_zero]
    exact ih more hx (neutral_check h rfl)
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih (Bool.and_eq_true_iff.mp syntaxOk).2 hx (neutral_check h rfl)
  | take _ ih => exact ih syntaxOk hx (take_check h)
  | call mem _ sub _ _ first second =>
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp syntaxOk
    have inner := first (Bool.and_eq_true_iff.mp (syntax_rule syn mem)).1 (Int.le_refl 0)
      (rule k syn mem)
    rw [List.append_cancel_right sub.forest_span] at inner
    exact From.join hx (from_zero inner) (second more hx (neutral_check h rfl))

/-- The complete span of a nonterminal is balanced even when it was
recognized inside a larger production and consulted the outer suffix. -/
theorem fragment (k : Pair) (syn : syntactic nt = true)
    (d : Derives c env [.call nt args] (ts ++ rest) rest) : Balanced k ts := by
  obtain ⟨p⟩ := d
  have h := from_zero (derived p (by simpa [syntaxAtoms] using syn) (Int.le_refl 0)
    (show check k [.call nt args] 0 = true from rfl))
  rwa [List.append_cancel_right p.forest_span] at h

/-- This applies to all syntactic goals, independently of preceding trivia,
early errors, ASI insertions, or the choice of grammatical arguments. -/
theorem parse (k : Pair) (syn : syntactic nt = true) (p : Parse c nt args ts) :
    Balanced k ts := by
  apply fragment (args := args) (env := fun _ => false) (c := c) (rest := []) k syn
  rw [List.append_nil]
  exact ⟨p⟩

theorem parameters (k : Pair) (p : Parse c .FormalParameters args ts) :
    Balanced k ts := parse k rfl p

theorem body (k : Pair) (kind : DynamicKind) (p : Parse c kind.bodyGoal args ts) :
    Balanced k ts := parse k (by cases kind <;> rfl) p


/-- A syntactic prefix never includes a closing delimiter after
a complete balanced fragment at the start of the stream. -/
theorem Balanced.no_cross (a : Balanced k ts) (ht : t.text.map Fin.val = [k.right])
    (ok : ∀ left right, us = left ++ right → 0 ≤ sum k left)
    (eq : us = ts ++ t :: tail) : False := by
  have le := ok (ts ++ [t]) tail (by rw [List.append_assoc]; exact eq)
  rw [append,a.total,cons,ht] at le
  cases k <;> contradiction

theorem Balanced.split {u : Token} (a : Balanced k ts) (b : Balanced k us)
    (ht : t.text.map Fin.val = [k.right]) (hu : u.text.map Fin.val = [k.right])
    (eq : ts ++ t :: rest = us ++ u :: suffix) : ts = us ∧ t = u ∧ rest = suffix := by
  rcases List.append_eq_append_iff.mp eq with ⟨more,rfl,e⟩|⟨more,rfl,e⟩
  · cases more with
    | nil => exact ⟨(List.append_nil _).symm,List.cons.inj e⟩
    | cons v vs =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact (a.no_cross ht b.prefix rfl).elim
  · cases more with
    | nil => exact ⟨List.append_nil _,List.cons.inj e.symm⟩
    | cons v vs =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact (b.no_cross hu a.prefix rfl).elim

private theorem prior (d : Derives c env [a] (ts ++ tail) tail) (syn : syntaxAtoms a)
    (hx : 0 ≤ x) (h : check k (a :: atoms) x)
    (ok : ∀ left right, us = left ++ right → 0 ≤ x + weight k a + sum k left) :
    ∀ left right, ts ++ us = left ++ right → 0 ≤ x + sum k left := by
  obtain ⟨d⟩ := d
  by_cases zero : weight k a = 0
  · have bal := from_zero (derived d (by simpa using syn) (Int.le_refl _) (single_check h zero))
    rw [List.append_cancel_right d.forest_span] at bal
    intro left right eq
    rcases List.append_eq_append_iff.mp eq with ⟨more,rfl,e⟩|⟨more,rfl,e⟩
    · rw [append,bal.total,Int.zero_add]
      simpa [zero] using ok _ _ e
    · exact Int.add_nonneg hx (bal.prefix _ _ rfl)
  · generalize eq : ts ++ tail = start at d
    cases d with
    | @word _ _ _ _ _ t text next =>
      cases next
      have same : ts = [t] := List.append_cancel_right eq
      subst ts
      rintro (_|⟨l,left⟩) right e
      · simpa [sum] using hx
      obtain ⟨rfl,e'⟩ := List.cons.inj e
      rw [cons,text,←Int.add_assoc]
      exact ok _ _ e'
    | _ => contradiction

open ASI

private theorem one (hx : 0 ≤ x) (ht : 0 ≤ x + delta k (t.text.map Fin.val)) :
    ∀ left right, [t] = left ++ right → 0 ≤ x + sum k left := by
  rintro (_|⟨l,left⟩) right e
  · simpa [sum] using hx
  obtain ⟨rfl,e'⟩ := List.cons.inj e
  cases left with
  | nil => simpa [sum] using ht
  | cons => contradiction

/-- The restricted constructor looks into just one atom, which can be
unbalanced in isolation. Carry the unchecked continuation of its enclosing
production so the same depth certificate still applies. -/
private theorem reached (d : ReachesWith c t rest seen env parent atoms ts role gap kind)
    (syn : atoms.all syntaxAtoms) (hx : 0 ≤ x) (ext : List Atom)
    (h : check k (atoms ++ ext) x) :
    ∀ left right, ts ++ [t] = left ++ right → 0 ≤ x + sum k left := by
  induction d generalizing x ext with
  | word text =>
    exact one hx (by rw [text]; exact (word_check h).1)
  | token lex =>
    obtain ⟨sub⟩ := lex
    have hd := (Bool.and_eq_true_iff.mp syn).1
    have left := token hd sub k.left (by cases k <;> decide)
    have right := token hd sub k.right (by cases k <;> decide)
    exact one hx (by simpa only [delta,left,right,ite_false,Int.add_zero] using hx)
  | prior past _ ih =>
    obtain ⟨hd,more⟩ := Bool.and_eq_true_iff.mp syn
    obtain ⟨le,next⟩ := next_check h
    rw [List.append_assoc]
    exact prior past hd hx h (ih more le ext next)
  | take _ ih =>
    have sub := (Bool.and_eq_true_iff.mp syn).1
    have inner := ih (by simpa [syntaxAtoms] using sub) (Int.le_refl _) [] (optional_check h)
    intro left right eq
    have := inner left right eq
    omega
  | call mem _ _ _ ih =>
    have head := (Bool.and_eq_true_iff.mp syn).1
    have inner := ih (Bool.and_eq_true_iff.mp (syntax_rule head mem)).1 (Int.le_refl _) []
      (by rw [List.append_nil]; exact rule k head mem)
    intro left right eq
    have := inner left right eq
    omega
  | restricted _ ih =>
    have head := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syn).2).1
    exact ih (by simpa using head) hx _ (neutral_check h rfl)

/-- Earlier siblings have complete derivations, but the route to the
next token may end inside an unfinished production. This bound therefore
does not require a completion of the input. -/
theorem before (k : Pair) (syn : syntactic goal = true)
    (d : atObserved c goal args ts t rest seen role gap kind) :
    ∀ left right, ts = left ++ right → 0 ≤ sum k left := by
  intro left right eq
  simpa using reached d (by simpa [syntaxAtoms] using syn) (Int.le_refl 0) []
    (show check k [.call goal args] 0 = true from rfl) left (right ++ [t])
    (by rw [eq,List.append_assoc])

/-- The next token itself also stays within the syntactic goal, including
when an immediately preceding no-LineTerminator condition was crossed. -/
theorem through (k : Pair) (syn : syntactic goal = true)
    (d : atToken c goal args ts t rest role gap kind) : 0 ≤ sum k (ts ++ [t]) := by
  simpa using reached d (by simpa [syntaxAtoms] using syn) (Int.le_refl 0) []
    (show check k [.call goal args] 0 = true from rfl) (ts ++ [t]) [] (List.append_nil _).symm

theorem Balanced.not_restricted (a : Balanced k ts) (syn : syntactic goal = true)
    (ht : t.text.map Fin.val = [k.right]) :
    ¬restrictedToken c goal args ts t rest := by
  rintro ⟨_,_,d⟩
  have le := through k syn d
  rw [append,a.total,cons,ht] at le
  cases k <;> contradiction

end Ecma262.Runtime.DynamicEarlyAudit.Balance
