module

public import Ecma262.Grammar.PatternEarlyAuditAssignment

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.PatternEarlyAudit
open StatementErrors Supplemental
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {c : Config} {n b lhs rhs out : Node} {xs : List Node} {ts eqs : Stream} {ρ : Env}
    {strict md web : Bool}

/-- A missing initializer occurs only in a binding-list position, never
inside a nested default expression or a destructuring binding. -/
inductive Missing : Node → Prop
  | bare {t u : Stream} {env σ : Env} {cs : List Node} :
      Missing (.production .LexicalBinding t env [.production .BindingIdentifier u σ cs])
  | entry {t : Stream} {env : Env} {cs : List Node} {item : Node}
      (mem : item ∈ cs) (miss : Missing item) : Missing (.production .BindingList t env cs)

theorem missing_iff (n : Node) : missingInitializer n = true ↔ Missing n := by
  constructor
  · induction n using childrenInduction with
    | step n ih =>
      unfold missingInitializer
      intro h
      cases n with
      | terminal | token => contradiction
      | production k t env cs =>
        rw [Node.fold,fold_children] at h
        split at h <;> try contradiction
        all_goals rename_i eq; simp only [Node.production.injEq] at eq; obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
        · simp only [List.any_eq_true,List.mem_map] at h
          obtain ⟨_,⟨_,mem,rfl⟩,yes⟩ := h
          exact .entry mem (ih _ mem yes)
        · exact .bare
  · intro miss
    induction miss with
    | bare => rfl
    | entry mem _ ih =>
      unfold missingInitializer
      rw [Node.fold,fold_children]
      exact List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,ih⟩

/-- The declaration check consults the immediately enclosing
LexicalDeclaration's constant flag, including using/await using.
A name in a default expression is not an extra binding. -/
theorem lexical_iff
    (ready : direct n .CoverAwaitExpressionAndAwaitUsingDeclarationHead = none)
    (found : direct n .BindingList = some b)
    (constant : isConstantDeclaration n = .ok con) :
    checkLexical (.production .LexicalDeclaration ts ρ [n]) = .ok () ↔
    ∃ names, boundNames b = .ok names ∧ letName ∉ names ∧ names.Nodup ∧
      (con = true → ¬ Missing b) := by
  cases points : boundNames b with
  | error =>
    simp [checkLexical,ready,found,points,Bind.bind,Except.bind]
  | ok names =>
    cases valid : validLexicalNames names <;> cases con <;>
      simp [checkLexical,ready,found,points,Bind.bind,Except.bind,constant,valid,pure,Except.pure,
        throw,MonadExcept.throw,←missing_iff] <;> simp_all [validLexicalNames]

theorem shorthand (ss : Stream) (env : Env) (cs tail : List Node) :
    validExpressionNode strict md web (.production .AssignmentProperty ts ρ
      (.production .IdentifierReference ss env cs :: tail)) = true ↔
    assignmentTargetType strict web (.production .IdentifierReference ss env cs) = .simple := by
  simp [validExpressionNode]

def assign (ts : Stream) (ρ : Env) (eqs : Stream) (lhs rhs : Node) :=
  Node.production .AssignmentExpression ts ρ [lhs,.terminal eqs,rhs]

private theorem complete_assign (word : spelling eqs = [61])
    (right : rhs.symbol = some .AssignmentExpression) :
    fullyRefined (assign ts ρ eqs lhs rhs) = true ↔
    (lhs.symbol = some .LeftHandSideExpression → isDestructuring lhs = false) ∧
      fullyRefined lhs = true ∧ fullyRefined rhs = true := by
  rw [complete_iff]
  simp [assign,request,assignmentRequest,assignmentContext,show terminal (.terminal eqs) [61] = true by simp [terminal,Node.text,Node.span,Node.symbol,word],
    Node.children,right,show fullyRefined (.terminal eqs) = true by rfl]


private theorem kept (word : spelling eqs = [61])
    (left : lhs.symbol = some .LeftHandSideExpression)
    (right : rhs.symbol = some .AssignmentExpression)
    (first : Refines c lhs x) (last : Refines c rhs y)
    (ready : fullyRefined (assign ts ρ eqs x y) = true) :
    TargetChoice c ρ lhs x ∧ FullyRefines c rhs y := by
  obtain ⟨off,a,b⟩ := (complete_assign word (last.symbol.symm.trans right)).mp ready
  exact ⟨.inr ⟨(preserved left first).symm.trans (off (first.symbol.symm.trans left)),first,a⟩,
    last,b⟩

theorem assignment_refined (word : spelling eqs = [61])
    (left : lhs.symbol = some .LeftHandSideExpression)
    (right : rhs.symbol = some .AssignmentExpression) :
    FullyRefines c (assign ts ρ eqs lhs rhs) out ↔
    ∃ x y, out = assign ts ρ eqs x y ∧ TargetChoice c ρ lhs x ∧ FullyRefines c rhs y := by
  have token : terminal (.terminal eqs) [61] = true := by simp [terminal,Node.text,Node.span,Node.symbol,word]
  constructor
  · rintro ⟨step,done⟩
    unfold assign at step
    generalize eq : [lhs,.terminal eqs,rhs] = cs at step
    cases step with
    | unchanged =>
      subst cs
      exact ⟨_,_,rfl,kept word left right .unchanged .unchanged done⟩
    | production below =>
      subst cs
      cases below with | cons h t =>
        cases t with | cons tok rest =>
          cases tok
          cases rest with | cons last r =>
            cases r
            exact ⟨_,_,rfl,kept word left right h last done⟩
    | assignment cover sym used parse sub rest =>
      unfold assignmentContext at used
      split at used <;> try contradiction
      · cases eq
        cases rest with | cons tok tail =>
          cases tok
          cases tail with | cons last r =>
            cases r
            obtain ⟨_,a,b⟩ := (complete_assign word (last.symbol.symm.trans right)).mp done
            have bareL : bare lhs = true := by simpa [←raw_target left,left,token,right] using used
            exact ⟨_,_,rfl,.inl ⟨bareL,parse,sub,a⟩,last,b⟩
      · simp at used
  · rintro ⟨x,y,rfl,h,last⟩
    have ready := (complete_assign (lhs := x) (ts := ts) (ρ := ρ)
      word (last.refines.symbol.symm.trans right)).mpr
    rcases h with ⟨bareL,parse,sub,done⟩|⟨off,step,done⟩
    · refine ⟨.assignment (nt := .AssignmentExpression) (before := []) (after := [.terminal eqs,rhs])
        lhs left ?_ parse sub (.cons .unchanged (.cons last.refines .nil)),ready ⟨?_,done,last.complete⟩⟩
      · simp [assignmentContext,left,raw_target left,bareL,token,right]
      · simp [←sub.symbol,parsed]
    · exact ⟨.production (.cons step (.cons .unchanged (.cons last.refines .nil))),
        ready ⟨fun _ => (preserved left step).trans off,done,last.complete⟩⟩

/-- The parent assignment uses the invalid-only test, whereas a target
inside its replacement pattern must be simple (rest_iff). -/
theorem assignment_iff (word : spelling eqs = [61])
    (left : lhs.symbol = some .LeftHandSideExpression)
    (right : rhs.symbol = some .AssignmentExpression) :
    (FullyRefines c (assign ts ρ eqs lhs rhs) out ∧ validExpressionNode strict md web out = true) ↔
    ∃ x y, out = assign ts ρ eqs x y ∧ FullyRefines c rhs y ∧
      ((bare lhs = true ∧ Replacement c ρ lhs x) ∨
       (bare lhs = false ∧ FullyRefines c lhs x ∧ assignmentTargetType strict web x ≠ .invalid)) := by
  have token : terminal (.terminal eqs) [61] = true := by simp [terminal,Node.text,Node.span,Node.symbol,word]
  have ordinary {x y : Node} (no : bare lhs = false) (step : FullyRefines c lhs x) :
      validExpressionNode strict md web (assign ts ρ eqs x y) = true ↔
        assignmentTargetType strict web x ≠ .invalid := by
    have notPattern : (x.symbol == some .AssignmentPattern) = false := by
      rw [←step.refines.symbol,left]; rfl
    simp [assign,validExpressionNode,ExpressionErrors.validAssignment,token,notPattern,preserved left step.refines,no]
  rw [assignment_refined word left right]
  constructor
  · rintro ⟨⟨x,y,rfl,choice,last⟩,ok⟩
    exact ⟨_,_,rfl,last,choice.imp_right (fun h => ⟨h.1,h.2,(ordinary h.1 h.2).mp ok⟩)⟩
  · rintro ⟨x,y,rfl,last,choice⟩
    refine ⟨⟨_,_,rfl,choice.imp_right (fun h => ⟨h.1,h.2.1⟩),last⟩,?_⟩
    rcases choice with ⟨_,nested⟩|⟨no,step,ok⟩
    · simp [assign,validExpressionNode,ExpressionErrors.validAssignment,token,nested.kind]
    · exact (ordinary no step).mpr ok

end Ecma262.Grammar.PatternEarlyAudit
