module

public import Ecma262.Runtime.Conformance
public import Ecma262.Grammar.Notation.Alphabet

@[expose] public section

namespace Ecma262.Runtime.Installation.Follow
open Grammar Conformance

/-- A production can end with a binding occurrence. Its caller must
supply a suffix that does not start with a colon. Verified below on
every production, including parameterized and Annex B alternatives. -/
def requires : NT → Bool
  | .ArrowParameters | .AsyncArrowBindingIdentifier | .BindingElement
  | .BindingElementList | .BindingElisionElement | .BindingIdentifier | .BindingList
  | .BindingProperty | .BindingPropertyList | .BindingRestElement | .BindingRestProperty
  | .CatchParameter | .ForBinding | .ForDeclaration | .FormalParameter | .FormalParameterList
  | .FormalParameters | .FunctionRestParameter | .ImportClause | .ImportSpecifier
  | .ImportedBinding | .ImportedDefaultBinding | .ImportsList | .LexicalBinding
  | .NameSpaceImport | .PropertySetParameterList | .SingleNameBinding | .UniqueFormalParameters
  | .VariableDeclaration | .VariableDeclarationList => true
  | _ => false

/-- These four calls supply their own non-colon first token. No such
guarantee is needed from the remaining nonterminals. -/
def protects : NT → Bool
  | .Initializer | .ClassTail | .ClassHeritage | .FromClause => true
  | _ => false

structure Check where
  valid : Bool
  guarded : Bool

def step : Atom → Check → Check
  | .chars _, tail | .char _, tail => ⟨tail.valid,false⟩
  | .word text, tail => ⟨tail.valid,decide (text ≠ [58])⟩
  | .noLT, tail | .look .., tail => tail
  | .call nt _, tail => ⟨tail.valid && (!requires nt || tail.guarded),protects nt⟩
  | .token nt _, tail => ⟨tail.valid && decide (nt ≠ .BindingIdentifier),false⟩
  | .opt a, tail =>
    let someCase := step a tail
    ⟨tail.valid && someCase.valid,tail.guarded && someCase.guarded⟩

def check (body : List Atom) (last : Bool) : Check := body.foldr step ⟨true,last⟩

def validRule (nt : NT) (r : Rule) : Bool :=
  let result := check r.rhs (requires nt)
  result.valid && (!protects nt || result.guarded)

def certificate :=
  (List.range (NT.ClassControlLetter.ctorIdx+1)).all fun i =>
    let nt := NT.ofNat i
    (Notation.variants nt).all (validRule nt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem generated : certificate = true := by decide +kernel

theorem rule_valid {cfg : Config} (mem : r ∈ productions cfg nt) :
    (check r.rhs (requires nt)).valid = true ∧
    (protects nt = true → (check r.rhs (requires nt)).guarded = true) := by
  have len : nt.ctorIdx < NT.ClassControlLetter.ctorIdx + 1 := by cases nt <;> decide
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  have rows := List.all_eq_true.mp generated _ (List.mem_range.mpr len)
  rw [eq] at rows
  have h := List.all_eq_true.mp rows _ (Notation.variant mem)
  exact ⟨(Bool.and_eq_true_iff.mp h).1, fun active => by
    simpa [active] using (Bool.and_eq_true_iff.mp h).2⟩

/-- Other forbidden extensions are checked at an individual production.
For BindingIdentifier the condition here comes from the containing text. -/
def Local (cfg : Config) : Prop :=
  ∀ {nt r ρ part suffix}, r ∈ productions cfg nt →
    (∀ p b, (p,b) ∈ r.conditions → ρ p = b) →
    Derivation cfg (productions cfg) ρ r.rhs (part ++ suffix) suffix →
    (nt = .BindingIdentifier → ¬colonNext suffix) →
    allowedUse cfg nt ρ r part suffix

theorem derive {cfg : Config} (localOK : Local cfg)
    (d : Derivation cfg (productions cfg) ρ body ts rest) :
    ∀ last, (check body last).valid = true → (last = true → ¬colonNext rest) →
      allowedDerivation d ∧ ((check body last).guarded = true → ¬colonNext ts) := by
  induction d with
  | done => exact fun _ _ tail => ⟨trivial,tail⟩
  | chars h _ ih | char h _ ih =>
    intro last ok tail
    exact ⟨(ih last ok tail).1,by intro h; contradiction⟩
  | word h _ ih =>
    intro last ok tail
    exact ⟨(ih last ok tail).1,fun guard colon => of_decide_eq_true guard (h.symm.trans colon)⟩
  | noLT _ _ ih | look _ _ ih => exact ih
  | skip _ ih =>
    intro last ok tail
    have a := ih last (Bool.and_eq_true_iff.mp ok).1 tail
    exact ⟨a.1,fun g => a.2 (Bool.and_eq_true_iff.mp g).1⟩
  | take _ ih =>
    intro last ok tail
    have a := ih last (Bool.and_eq_true_iff.mp ok).2 tail
    exact ⟨a.1,fun g => a.2 (Bool.and_eq_true_iff.mp g).2⟩
  | @call nt r env args part mid body rest rule enabled sub _ _ inside more =>
    intro last ok tail
    obtain ⟨valid,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨after,nonColon⟩ := more last valid tail
    have bound : requires nt = true → ¬colonNext mid := by
      intro req
      apply nonColon
      change (!requires nt || (check body last).guarded) = true at test
      simpa [req] using test
    obtain ⟨ruleOK,first⟩ := rule_valid rule
    obtain ⟨safe,starts⟩ := inside (requires nt) ruleOK bound
    have use := localOK rule enabled sub (fun eq => bound (eq.symm ▸ rfl))
    exact ⟨⟨use,safe,after⟩,fun g => starts (first g)⟩
  | @token nt _ _ _ _ _ _ _ _ inside more =>
    intro last ok tail
    obtain ⟨valid,ne⟩ := Bool.and_eq_true_iff.mp ok
    have sub := inside true (by simp [check,step]) (by simp [colonNext])
    exact ⟨⟨fun eq => False.elim (of_decide_eq_true ne eq),sub.1,(more last valid tail).1⟩,
      by intro h; contradiction⟩

end Ecma262.Runtime.Installation.Follow
