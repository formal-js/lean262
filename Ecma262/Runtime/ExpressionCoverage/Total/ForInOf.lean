module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar ASI ScriptSyntax SourceAgreement.Localization Layouts LoopAudit
open StatementAudit.Bindings (Retained)
open StatementAudit.ForLoops (position project)
open FunctionLists Flow.ForInOf StatementErrors

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {k : NT} {x y : Node} {ctx : Context}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node} {l : Labels.Context}

namespace Enumeration

private def permitted : Option Slot → Bool
  | some (.word _) => true
  | some (.call nt) => allowed.contains nt
  | none => false

private def separate : Option Slot → Option Slot → Bool
  | some (.call .Statement), some (.call .Statement)
  | some (.call .ForDeclaration), some (.call .ForDeclaration) => false
  | _, _ => true

private def initializer : Option Slot → Bool
  | some (.call .Initializer) => true
  | _ => false

private def regular (slots : List (Option Slot)) : Bool :=
  slots.any initializer ||
    (slots.all permitted && decide (slots.Pairwise (fun a b => separate a b = true)))

/-- The primary rows allow at most one statement and one lexical
declaration. Projection keeps the role of a refined assignment pattern.
The optional initialized for-in production is distinguished first. -/
private theorem positions (p : Retained c .ForInOfStatement (.production .ForInOfStatement ts ρ xs))
    (no : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Initializer = none) :
    (∀ x ∈ xs, permitted (position x) = true) ∧
    xs.Pairwise (fun a b => separate (position a) (position b) = true) := by
  have checked : ((rows c .ForInOfStatement).map (List.map project)).all regular = true := by
    cases c with
    | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl
  have ok := List.all_eq_true.mp checked _ (Flow.ForInOf.row p)
  rcases Bool.or_eq_true_iff.mp ok with init|main
  · obtain ⟨slot,mem,yes⟩ := List.any_eq_true.mp init
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    apply False.elim
    apply List.find?_eq_none.mp no x m
    cases x with
    | token | terminal => contradiction
    | production nt =>
      change initializer (some (ForOfAudit.role (.call nt))) = true at yes
      unfold ForOfAudit.role at yes
      split at yes
      · contradiction
      · unfold initializer at yes
        split at yes <;> first | contradiction | rename_i eq; cases eq; rfl
  · obtain ⟨all,pairs⟩ := Bool.and_eq_true_iff.mp main
    exact ⟨fun _ m => List.all_eq_true.mp all _ (List.mem_map_of_mem m),
      List.pairwise_map.mp (of_decide_eq_true pairs)⟩

private theorem unique (pairs : xs.Pairwise (fun a b => separate (position a) (position b) = true))
    (allowed : ∀ x ∈ xs, permitted (position x) = true)
    (m : Node.production k us σ ys ∈ xs) (tag : k = .Statement ∨ k = .ForDeclaration) :
    StatementErrors.direct (.production .ForInOfStatement ts ρ xs) k = some (.production k us σ ys) := by
  unfold StatementErrors.direct
  simp only [Node.children]
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp pairs
    rw [List.find?_cons]
    rcases List.mem_cons.mp m with rfl|m
    · simp [Node.symbol]
    split
    · rename_i hit
      have ok := allowed _ (.head _)
      have ne := diff _ m
      have eq : a.symbol = some k := eq_of_beq hit
      cases a with
      | terminal | token => contradiction
      | production nt =>
        cases eq
        rcases tag with rfl|rfl <;> contradiction
    exact ih rest (fun _ h => allowed _ (.tail _ h)) m


private theorem word {w : List Nat} (yes : Supplemental.terminal x w = true) :
    ∃ ts, x = .terminal ts ∧ spelling ts = w := by
  cases x with
  | terminal ts => exact ⟨_,rfl,eq_of_beq (Bool.and_eq_true_iff.mp yes).2⟩
  | token | production => contradiction

private theorem initiated
    (pass : checkForInInitializer c (.production .ForInOfStatement ts ρ xs) = .ok ()) :
    Flow.ForInOf.Annex.header ts ρ xs = true := by
  unfold checkForInInitializer at pass
  split at pass
  · rename_i head initialized
    have good : validIdentifier false false head.identifier = true := by
      cases e : validIdentifier false false head.identifier <;> first | rfl | skip
      simp only [e,Bool.false_eq_true,ite_false] at pass
      split at pass <;> contradiction
    unfold initializedForIn? at initialized
    split at initialized
    · rename_i shape
      cases shape
      simp only [guard] at initialized
      split at initialized
      · rename_i condition
        cases initialized
        simp only [Bool.and_eq_true] at condition
        obtain ⟨⟨⟨⟨f,lp⟩,v⟩,op⟩,rp⟩ := condition
        obtain ⟨_,rfl,hf⟩ := word f
        obtain ⟨_,rfl,hl⟩ := word lp
        obtain ⟨_,rfl,hv⟩ := word v
        obtain ⟨_,rfl,ho⟩ := word op
        obtain ⟨_,rfl,hr⟩ := word rp
        simp [Flow.ForInOf.Annex.header,hf,hl,hv,ho,hr]
        exact good
      · contradiction
    · contradiction
  · contradiction


private theorem declarations {web : Bool}
    (pass : checkIteration c web (.production .ForInOfStatement ts ρ xs) = .ok ())
    (stmt : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Statement = some x)
    (no : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Initializer = none)
    (decl : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .ForDeclaration =
      some (.production .ForDeclaration us σ ys)) :
    validChild x (.production .ForDeclaration us σ ys) = true := by
  simp only [checkIteration,stmt,no,Option.isSome_none,Bool.false_eq_true,ite_false,Node.symbol,
    decl] at pass
  cases labelled : isLabelledFunction x <;> rw [labelled] at pass <;> try contradiction
  cases e : boundNames (.production .ForDeclaration us σ ys) with
  | error => rw [e] at pass; contradiction
  | ok names =>
    rw [e] at pass
    cases valid : validLexicalNames names <;>
      simp only [Bind.bind,Except.bind,valid,Bool.false_eq_true,ite_false,ite_true] at pass
    · contradiction
    cases f : varDeclaredNames x with
    | error => rw [f] at pass;contradiction
    | ok vars =>
      rw [f] at pass
      cases disjoint : names.any vars.contains
      · simp [validChild,Flow.ForInOf.allowed,e,f,disjoint,valid]
      · simp only [disjoint,ite_true] at pass
        contradiction

private theorem ordinary {cfg : Config} {web : Bool}
    (p : Retained c .ForInOfStatement (.production .ForInOfStatement ts ρ xs))
    (pass : checkIteration cfg web (.production .ForInOfStatement ts ρ xs) = .ok ())
    (stmt : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Statement = some x)
    (no : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Initializer = none) :
    Flow.ForInOf.header ts ρ xs = true := by
  obtain ⟨all,pairs⟩ := positions p no
  simp only [Flow.ForInOf.header,stmt,List.all_eq_true]
  intro n mem
  have ok := all _ mem
  cases n with
  | terminal => rfl
  | token => contradiction
  | production nt span env children =>
    have tag : allowed.contains nt = true := by
      by_cases eq : nt = .AssignmentPattern
      · subst nt; rfl
      change permitted (some (ForOfAudit.role (.call nt))) = true at ok
      unfold ForOfAudit.role at ok
      split at ok
      · rename_i e;cases e;contradiction
      · exact ok
    by_cases decl : nt = .ForDeclaration
    · subst nt
      exact declarations pass stmt no (unique pairs all mem (.inr rfl))
    by_cases body : nt = .Statement
    · subst nt
      have same := unique (ts := ts) (ρ := ρ) pairs all mem (.inl rfl)
      rw [same] at stmt
      cases stmt
      simp only [checkIteration,same,no,Option.isSome_none,Bool.false_eq_true,ite_false] at pass
      cases e : isLabelledFunction (.production .Statement span env children)
      · simp [validChild,e,List.contains_iff_mem.mp tag]
      · rw [e] at pass;contradiction
    simp [validChild,decl,body,List.contains_iff_mem.mp tag]

end Enumeration

/-- At an accepted occurrence, the actual iteration early-error check
selects the ordinary or the initialized Annex B header. -/
theorem forInOf (site : Nested.Site ctx (.production .ForInOfStatement ts ρ xs)) :
    (Flow.ForInOf.header ts ρ xs || Flow.ForInOf.Annex.header ts ρ xs) = true := by
  obtain ⟨_,p⟩ := generated site
  obtain ⟨_,_,_,_,ok,found,mode,same⟩ := site
  obtain ⟨_,pass,_,_⟩ := Flow.validation_at ok found mode same (.self _)
  simp only [accepted,validStatementNode,Node.symbol] at pass
  cases stmt : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Statement with
  | none => simp only [checkIteration,stmt] at pass;contradiction
  | some child =>
    apply Bool.or_eq_true_iff.mpr
    cases init : StatementErrors.direct (.production .ForInOfStatement ts ρ xs) .Initializer with
    | none => exact .inl (Enumeration.ordinary p pass stmt init)
    | some value =>
      simp only [checkIteration,stmt,init,Option.isSome_some,ite_true] at pass
      exact .inr (Enumeration.initiated pass)

/-- The nine standard rows prohibit a labelled function in the body.
The separate web-legacy row does not impose this condition. -/
theorem forInOf_body (site : Nested.Site ctx (.production .ForInOfStatement ts ρ xs))
    (mem : Node.production .Statement us σ ys ∈ xs) :
    isLabelledFunction (.production .Statement us σ ys) = false ∨
      Flow.ForInOf.Annex.header ts ρ xs = true := by
  rcases Bool.or_eq_true_iff.mp (forInOf site) with h|h
  · exact .inl (Flow.ForInOf.notLabelled h mem)
  · exact .inr h

/-- ForInOfStatement propagates the nesting context unchanged.
Its enclosing IterationStatement already sets the iteration flag. -/
theorem forInOf_nesting (mem : x ∈ xs)
    (safe : Labels.inspect .nesting (.production .ForInOfStatement ts ρ xs) l = false) :
    Labels.inspect .nesting x l = false := by
  change (if !xs.any (·.symbol == some .Initializer) && false then true
    else (Node.foldChildren _ xs).any (fun f : Labels.Context → Bool => f l)) = false at safe
  rw [Bool.and_false,Supplemental.fold_children,List.any_map] at safe
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp safe _ mem)

end Ecma262.Runtime.ExpressionCoverage.Total
