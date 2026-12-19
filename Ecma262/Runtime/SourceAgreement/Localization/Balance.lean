module

public import Ecma262.Runtime.SourceAgreement.Localization

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Parens
open Grammar LexicalAudit

def bump (n : Nat) (text : List Nat) : Option Nat :=
  if text = [40] then some (n+1) else
  if text = [41] then (if n = 0 then none else some (n-1))
  else some n

def walk (n : Nat) : Stream → Option Nat
  | [] => some n
  | t :: ts => (bump n (t.text.map Fin.val)).bind fun k => walk k ts

theorem walk_append (n : Nat) (xs ys : Stream) :
    walk n (xs ++ ys) = (walk n xs).bind fun m => walk m ys := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,walk]
    cases bump n (x.text.map Fin.val) <;> simp [ih]

theorem shift (h : bump n txt = some m) (k : Nat) : bump (n+k) txt = some (m+k) := by
  unfold bump at h ⊢
  split at h
  · rename_i e; simp [e] at h ⊢;omega
  · rename_i no
    split at h
    · rename_i e
      split at h
      · contradiction
      · have ne : n+k ≠ 0 := by omega
        simp [e] at h ⊢;omega
    · rename_i ne
      simp [no,ne] at h ⊢;omega

theorem walk_shift (h : walk n ts = some m) (k : Nat) :
    walk (n+k) ts = some (m+k) := by
  induction ts generalizing n with
  | nil => cases h;rfl
  | cons t ts ih =>
    rw [walk] at h ⊢
    cases eq : bump n (t.text.map Fin.val) with
    | none => rw [eq] at h;contradiction
    | some i =>
      rw [eq] at h
      rw [shift eq k]
      exact ih h

private def change : Atom → List Nat
  | .word text => text
  | _ => []

private def neutral : Atom → Bool
  | .opt a => change a != [40] && change a != [41] && neutral a
  | _ => true

private def test (n : Nat) : List Atom → Option Nat
  | [] => some n
  | a :: xs => (bump n (change a)).bind fun k => test k xs

private def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    (productions c (NT.ofNat i)).all fun r => r.rhs.all neutral && test 0 r.rhs == some 0

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
private theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    r.rhs.all neutral = true ∧ test 0 r.rhs = some 0 := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at cert
  have h := List.all_eq_true.mp cert _ member
  exact ⟨(Bool.and_eq_true_iff.mp h).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2⟩

private def excluded : List NT :=
  [.BinaryIntegerLiteral,.BooleanLiteral,.DecimalBigIntegerLiteral,.DecimalDigit,
   .DecimalIntegerLiteral,.DecimalLiteral,.HexIntegerLiteral,.IdentifierName,
   .IdentifierStart,.IdentifierStartChar,.LegacyOctalIntegerLiteral,
   .NoSubstitutionTemplate,.NonDecimalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
   .NonZeroDigit,.NullLiteral,.NumericLiteral,.OctalIntegerLiteral,.PrivateIdentifier,
   .RegularExpressionLiteral,.StringLiteral,.TemplateHead,.TemplateMiddle,
   .TemplateTail,.UnicodeIDStart]

private theorem closed (c : Config) (eq : p = 40 ∨ p = (41 : CodePoint)) :
    ParseFailure.Closed c excluded p := by rcases eq with rfl|rfl <;> rfl

private theorem unaffected (syn : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) ρ [.call nt args] (input ps) []) (n : Nat) :
    bump n (ps.map Fin.val) = some n := by
  have member : nt ∈ excluded := by
    simp only [syntaxAtoms,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at syn
    rcases syn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have bad {p : CodePoint} (eq : p = 40 ∨ p = 41) (h : ps.map Fin.val = [p.val]) : False := by
    rcases ps with _|⟨q,_|⟨r,rs⟩⟩ <;> simp at h
    have same : q = p := Fin.ext h
    subst p
    exact ParseFailure.Closed.noStart (closed c eq) d (List.contains_iff_mem.mpr member)
      (t := ⟨[q],false,[]⟩) (tail := []) (suffix := []) rfl rfl
  unfold bump
  have no₁ : ps.map Fin.val ≠ [40] := bad (.inl rfl)
  have no₂ : ps.map Fin.val ≠ [41] := bad (.inr rfl)
  simp [no₁,no₂]


private theorem based (d : Derivation c (productions c) ρ body ts rest)
    (syn : body.all syntaxAtoms = true) (safe : body.all neutral = true)
    (testOK : test n body = some 0) :
    walk n (d.forest.flatMap Node.span) = some 0 := by
  induction d generalizing n with
  | done => exact testOK
  | char | chars => simp [syntaxAtoms] at syn
  | word eq _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.singleton_append,walk,eq]
    rw [test] at testOK
    unfold change at testOK
    cases h : bump n _ <;> rw [h] at testOK
    · contradiction
    · exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 testOK
  | token sub _ _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.singleton_append,walk,
      unaffected (Bool.and_eq_true_iff.mp syn).1 sub n]
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 testOK
  | look _ _ ih | noLT _ _ ih | skip _ ih =>
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 testOK
  | @take _ a body _ _ _ ih =>
    have head : neutral (.opt a) = true := (Bool.and_eq_true_iff.mp safe).1
    simp [neutral] at head
    have ok : bump n (change a) = some n := by simp [bump,head.1.1,head.1.2]
    exact ih syn (Bool.and_eq_true_iff.mpr ⟨head.2,(Bool.and_eq_true_iff.mp safe).2⟩)
      (n := n) (by rw [test,ok];exact testOK)
  | call mem _ sub _ _ first second =>
    have head := (Bool.and_eq_true_iff.mp syn).1
    obtain ⟨ne,yes⟩ := rule head mem
    have under := first (Bool.and_eq_true_iff.mp (syntax_rule head mem)).1 ne yes
    rw [List.append_cancel_right sub.forest_span] at under
    have part := walk_shift under n
    simp only [Nat.zero_add] at part
    simp only [Derivation.forest,List.flatMap_cons,Node.span,walk_append,part]
    exact second (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp safe).2 testOK


/-- Parenthesis depth never drops below its starting value in a syntactic
production and returns to that value at the end. Count whole tokens only.
Parentheses inside strings, template chunks, and regexp tokens do not count. -/
theorem balanced_rule (syn : syntactic nt = true) (member : r ∈ productions c nt)
    (d : Derivation c (productions c) ρ r.rhs (part ++ rest) rest) (n : Nat) :
    walk n part = some n := by
  obtain ⟨neutrality,result⟩ := rule syn member
  have h := based d (Bool.and_eq_true_iff.mp (syntax_rule syn member)).1 neutrality result
  rw [List.append_cancel_right d.forest_span] at h
  simpa only [Nat.zero_add] using walk_shift h n

theorem balanced (syn : syntactic nt = true)
    (d : Derivation c (productions c) ρ [.call nt args] (part ++ rest) rest) (n : Nat) :
    walk n part = some n := by
  have h := based d (by simpa [syntaxAtoms] using syn) rfl (n := 0) rfl
  rw [List.append_cancel_right d.forest_span] at h
  simpa only [Nat.zero_add] using walk_shift h n

def Wrapped (ts : Stream) : Prop :=
  ∃ l inside r, ts = l :: (inside ++ [r]) ∧ l.text.map Fin.val = [40] ∧
    r.text.map Fin.val = [41] ∧ walk 0 inside = some 0

private theorem proper (x : Wrapped xs) (y : Wrapped ys) (eq : xs = extra ++ ys)
    (bal : walk 0 extra = some 0) : extra = [] := by
  obtain ⟨l,inside,r,rfl,left,_,valid⟩ := x
  obtain ⟨a,mid,b,rfl,_,_,_⟩ := y
  cases extra with
  | nil => rfl
  | cons t pre =>
    obtain ⟨rfl,tail⟩ := List.cons.inj eq
    have rearrange : inside ++ [r] = (pre ++ a :: mid) ++ [b] := by simpa using tail
    have len : inside.length = (pre ++ a :: mid).length := by
      have lengths := congrArg List.length rearrange
      simp at lengths ⊢; omega
    rw [(List.append_inj rearrange len).1,walk_append] at valid
    rw [walk,left] at bal
    have depth : walk (0+1) pre = some 0 := bal
    cases h : walk 0 pre with
    | none => rw [h] at valid;contradiction
    | some i =>
      rw [walk_shift h 1] at depth
      cases depth

/-- Two parses agreeing on the complete span must put a final matched pair
at the very same offset, regardless of nested subexpressions. -/
theorem split_unique (p : walk 0 a = some 0) (q : walk 0 b = some 0)
    (x : Wrapped xs) (y : Wrapped ys) (eq : a ++ xs = b ++ ys) : a = b ∧ xs = ys := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩ | ⟨extra,rfl,h⟩
  · rw [walk_append,p] at q
    have empty := proper x y h q
    simp [h,empty]
  · rw [walk_append,q] at p
    have empty := proper y x h p
    simp [h,empty]

private theorem wrapped_body (mem : r ∈ productions c .Arguments)
    (d : Derivation c (productions c) env r.rhs ts []) : Wrapped ts := by
  change r ∈ rulesArguments at mem
  simp only [rulesArguments,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · cases d with
    | word l d => cases d with
      | word r d => cases d;exact ⟨_,[],_,rfl,l,r,rfl⟩
  · cases d with
    | word l d => cases d with
      | call member _ sub _ d =>
        have ok := balanced_rule (nt := .ArgumentList) rfl member sub 0
        cases d with
        | skip d => cases d with
          | word r d => cases d;exact ⟨_,_,_,rfl,l,r,ok⟩
        | take d => cases d with
          | word comma d => cases d with
            | word r d =>
              cases d
              rename_i part _ _ t u
              refine ⟨_,part ++ [t],_,?_,l,r,?_⟩
              · simp
              · rw [walk_append, ok]
                simp only [Option.bind_some,walk,comma];rfl

theorem arguments
    (d : Derivation c (productions c) env [.call .Arguments args] ts []) : Wrapped ts := by
  cases d with
  | call member _ sub _ d => cases d;exact wrapped_body member sub

end Ecma262.Runtime.SourceAgreement.Localization.Parens
