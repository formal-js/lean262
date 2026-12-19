module

public import Ecma262.Runtime.SourceAgreement.Localization.Frontier

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Comma
open Grammar LexicalAudit Layouts Chart.LexicalTotal

structure Mask where
  empty : Bool
  first : Bool
  last : Bool

def info (nt : NT) : Mask where
  empty := Rank.nullable nt
  first := match nt with
    | .ElementList | .Elision | .AssignmentElementList | .AssignmentElisionElement
    | .BindingElementList | .BindingElisionElement => true
    | _ => false
  last := match nt with
    | .Elision | .UniqueFormalParameters | .FormalParameters => true
    | _ => false

def unit : Mask := ⟨true,false,false⟩

def cat (a b : Mask) : Mask :=
  ⟨a.empty && b.empty, a.first || (a.empty && b.first), b.last || (b.empty && a.last)⟩

def symbol : Atom → Mask
  | .word w => ⟨false,w == [44],w == [44]⟩
  | .token .. => ⟨false,false,false⟩
  | .call nt _ => info nt
  | .opt a => {symbol a with empty := true}
  | _ => unit

def row : List Atom → Mask
  | [] => unit
  | a :: rest => cat (symbol a) (row rest)

def within (a b : Mask) :=
  (!a.empty || b.empty) && (!a.first || b.first) && (!a.last || b.last)

def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    let nt := NT.ofNat i
    (productions c nt).all fun r => within (row r.rhs) (info nt)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem rule (syn : syntactic nt = true) (m : r ∈ productions c nt) :
    within (row r.rhs) (info nt) = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at cert
  exact List.all_eq_true.mp cert _ m

def mark (t : Token) := t.text.map Fin.val == [44]

structure Covered (m : Mask) (ts : Stream) : Prop where
  empty : ts = [] → m.empty = true
  first : ∀ t rest, ts = t :: rest → mark t = true → m.first = true
  last : ∀ t rest, ts = rest ++ [t] → mark t = true → m.last = true

theorem Covered.weaken (h : Covered a ts) (ok : within a b = true) : Covered b ts := by
  simp only [within,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  constructor
  · intro eq
    exact ok.1.1.resolve_left (by rw [h.empty eq];decide)
  · intro t rest eq yes
    exact ok.1.2.resolve_left (by rw [h.first _ _ eq yes];decide)
  · intro t rest eq yes
    exact ok.2.resolve_left (by rw [h.last _ _ eq yes];decide)

theorem Covered.nil (yes : m.empty = true) : Covered m [] :=
  ⟨fun _ => yes,by intros;contradiction,by intros;rename_i eq _;simp at eq⟩

theorem Covered.one (t : Token) : Covered ⟨false,mark t,mark t⟩ [t] := by
  refine ⟨by intros;contradiction,?_,?_⟩
  · intro u rest eq yes;cases eq;exact yes
  · intro u rest eq yes
    have same := congrArg List.getLast? eq
    simp at same
    exact same ▸ yes

theorem Covered.append (p : Covered a xs) (q : Covered b ys) : Covered (cat a b) (xs ++ ys) := by
  constructor
  · intro eq
    obtain ⟨l,r⟩ := List.append_eq_nil_iff.mp eq
    exact Bool.and_eq_true_iff.mpr ⟨p.empty l,q.empty r⟩
  · intro t rest eq yes
    apply Bool.or_eq_true_iff.mpr
    cases xs with
    | nil => exact .inr (Bool.and_eq_true_iff.mpr ⟨p.empty rfl,q.first _ _ eq yes⟩)
    | cons x xs =>
      cases eq
      exact .inl (p.first _ _ rfl yes)
  · intro t rest eq yes
    apply Bool.or_eq_true_iff.mpr
    rcases List.append_eq_append_iff.mp eq with ⟨z,_,h⟩|⟨z,rfl,h⟩
    · exact .inl (q.last _ _ h yes)
    · cases z with
      | nil =>
        simp at h
        exact .inl (q.last t [] h.symm yes)
      | cons x z =>
        obtain ⟨rfl,fin⟩ := List.cons.inj h
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp fin.symm
        exact .inr (Bool.and_eq_true_iff.mpr ⟨q.empty rfl,p.last _ _ rfl yes⟩)


private theorem noToken (h : syntaxAtoms (.token nt args) = true)
    (d : Derivation c (productions c) env [.call nt args] (input t.text) []) :
    mark t = false := by
  have same := Nesting.lexical_sound h d
  have full : (Nesting.lexical nt).2 = 14 := by
    unfold Nesting.lexical;split <;> rfl
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [beq_iff_eq.mp yes] at same
  rw [←same] at full
  contradiction

private theorem optional (a b : Mask) : within (cat a b) (cat {a with empty := true} b) = true := by
  simp only [within,cat]
  cases a with
  | mk x y z => cases x <;> simp <;> grind

private theorem given (d : Derivation c (productions c) env body ts rest)
    (syn : body.all syntaxAtoms = true) : Covered (row body) (d.forest.flatMap Node.span) := by
  induction d with
  | done => exact .nil rfl
  | char | chars => simp [syntaxAtoms] at syn
  | @word _ _ _ _ _ t eq _ ih =>
    subst_vars
    exact (Covered.one t).append (ih (Bool.and_eq_true_iff.mp syn).2)
  | @token _ _ _ _ _ _ t sub _ _ ih =>
    have first := Covered.one t
    rw [noToken (Bool.and_eq_true_iff.mp syn).1 sub] at first
    exact first.append (ih (Bool.and_eq_true_iff.mp syn).2)
  | look _ _ ih | noLT _ _ ih | skip _ ih =>
    exact (Covered.nil rfl).append (ih (Bool.and_eq_true_iff.mp syn).2)
  | @take _ a body _ _ _ ih => exact (ih syn).weaken (optional (symbol a) (row body))
  | call mem _ sub _ _ first second =>
    have head := (Bool.and_eq_true_iff.mp syn).1
    have h := (first (Bool.and_eq_true_iff.mp (syntax_rule head mem)).1).weaken (rule head mem)
    rw [List.append_cancel_right sub.forest_span] at h
    exact h.append (second (Bool.and_eq_true_iff.mp syn).2)

theorem covered (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs) :
    Covered (info nt) ts := by
  obtain ⟨_,m,_,_,d,rfl⟩ := h
  have p := (given d (Bool.and_eq_true_iff.mp (syntax_rule syn m)).1).weaken (rule syn m)
  rwa [List.append_cancel_right d.forest_span] at p

end Ecma262.Runtime.SourceAgreement.Localization.Comma
