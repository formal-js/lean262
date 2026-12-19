module

public import Ecma262.Runtime.ExpressionCoverage.Script
public import Ecma262.Runtime.StatementAudit.ForLoops
public import Ecma262.Runtime.StatementAudit.BindingPatterns
public import Ecma262.Runtime.StatementAudit.BodiesCore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}

/-- Provenance of all immediate grammar operands before cover replacement. -/
private def RawCalls (c : Config) (xs : List Node) :=
  ∀ nt t e ns, Node.production nt t e ns ∈ xs → ∃ rest, Licensed c nt e t rest ns

private theorem rawCalls (p : Fits c ρ as xs) : RawCalls c xs := by
  induction p with
  | done => intro _ _ _ _ m; contradiction
  | word _ _ ih | token _ ih =>
    intro _ _ _ _ m
    cases m with | tail _ mem => exact ih _ _ _ _ mem
  | call _ lic _ ih =>
    intro _ _ _ _ m
    cases m with
    | head => exact ⟨_,lic⟩
    | tail _ mem => exact ih _ _ _ _ mem

private def Calls (c : Config) (xs : List Node) :=
  ∀ nt t e ns, Node.production nt t e ns ∈ xs → Called c (.production nt t e ns)

private theorem restoreCalls (p : RawCalls c xs) (step : RefinesChildren c xs ys)
    (marks : List Bool) : Calls c (LegacyAudit.restored marks ys) := by
  induction xs generalizing ys marks with
  | nil => cases step; intro _ _ _ _ m; contradiction
  | cons a xs ih =>
    cases step
    rename_i head rest
    intro nt t e ns mem
    rw [LegacyAudit.restored] at mem
    rcases List.mem_cons.mp mem with eq|more
    · rw [eq]
      cases a with
      | terminal | token => cases head; contradiction
      | production =>
        obtain ⟨_,lic⟩ := p _ _ _ _ (.head _)
        exact .mk lic head _
    · exact ih (fun _ _ _ _ h => p _ _ _ _ (.tail _ h)) rest _ _ _ _ _ more

private theorem keepBefore {before : List Node} (step : RefinesChildren c xs ys) :
    RefinesChildren c (before ++ xs) (before ++ ys) := by
  induction before with
  | nil => exact step
  | cons _ _ ih => exact .cons .unchanged ih

/-- In a supplemental loop parse, the replacement comes from the actual
AssignmentPattern parse. The other children retain their original rows. -/
private theorem replaceCalls {before after : List Node} {cover : Node}
    (p : RawCalls c (before ++ cover :: after))
    (parse : Parse c .AssignmentPattern args inputTokens) (sub : Refines c (root parse) x)
    (more : RefinesChildren c after ys) (marks : List Bool) :
    Calls c (LegacyAudit.restored marks (before ++ x :: ys)) := by
  apply restoreCalls _ (keepBefore (.cons sub more))
  intro nt t e ns m
  rcases List.mem_append.mp m with first|rest
  · exact p _ _ _ _ (List.mem_append_left _ first)
  rcases List.mem_cons.mp rest with eq|last
  · cases parse with
    | call mem guard d check done =>
      cases done
      simp only [root,List.append_nil] at eq
      cases eq
      exact ⟨_,_,mem,guard,check,d,rfl⟩
  exact p _ _ _ _ (List.mem_append_right _ (.tail _ last))

theorem loopCalls (origin : Origin c (.production k ts ρ xs))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement) :
    ∀ nt t e ns, Node.production nt t e ns ∈ xs → Called c (.production nt t e ns) := by
  obtain ⟨_,_,_,_,marks,lic,step,eq⟩ := origin.invert
  obtain ⟨_,_,fit⟩ := layout (by rcases kind with rfl|rfl <;> rfl) lic
  have raw := rawCalls fit
  cases step with
  | unchanged =>
    rw [LegacyAudit.production] at eq
    cases eq
    exact restoreCalls raw (unchanged _) marks
  | production below =>
    rw [LegacyAudit.production] at eq
    cases eq
    exact restoreCalls raw below marks
  | assignment _ _ _ parse sub more =>
    rw [LegacyAudit.production] at eq
    cases eq
    exact replaceCalls raw parse sub more marks
  | _ => simp at kind

def childrenKinds := [NT.Expression,.AssignmentExpression,.Initializer,.Statement,
    .VariableDeclarationList,.LexicalDeclaration,.LeftHandSideExpression,.AssignmentPattern,
    .ForBinding,.ForDeclaration,.BindingIdentifier]

private def allowed : Option Slot → Bool
  | some (.call nt) => childrenKinds.contains nt
  | _ => true

theorem loopChild (origin : Origin c (.production k ts ρ xs))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (mem : Node.production nt us σ ys ∈ xs) : nt ∈ childrenKinds := by
  have table : ((rows c k).map (List.map project)).all (·.all allowed) = true := by
    rcases kind with rfl|rfl
    · rfl
    · cases c with
      | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl
  have yes := List.all_eq_true.mp (List.all_eq_true.mp table _ (row origin kind)) _
    (List.mem_map_of_mem (f := position) mem)
  by_cases eq : nt = .AssignmentPattern
  · subst nt; decide
  have role : ForOfAudit.role (.call nt) = .call nt := by
    unfold ForOfAudit.role
    split <;> first | rfl | rename_i clash; cases clash; contradiction
  simp only [position,role,allowed,List.contains_iff_mem] at yes
  exact yes

structure At (r : Realm) (opts : Options) (n : Node) (path : List Nat) (k : NT) (x : Node) : Prop where
  found : AnnexC.occurrence n path.reverse = some x
  same : Inherit n path x
  input : Input (ExpressionCoverage.script r opts n) k x

theorem At.down (a : At r opts n path k (.production k ts ρ xs))
    (kind : k ∈ [NT.ForStatement,.ForInOfStatement,.ForBinding,.ForDeclaration,
      .UsingDeclaration,.AwaitUsingDeclaration,.LexicalDeclaration,.Statement,.ExpressionStatement,.ThrowStatement])
    (pos : xs[i]? = some x) (raw : Retained (base r) nt x) : At r opts n (i::path) nt x := by
  have found : AnnexC.occurrence n (i::path).reverse = some x := by
    rw [List.reverse_cons]; exact occurrence_child a.found pos
  have pass : Inherit n (i::path) x := by
    intro outer rest
    rw [List.reverse_cons,List.append_assoc,a.same]
    simp only [List.singleton_append,StrictMode.atPath,Node.children,pos]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases outer <;> cases x <;> rfl
  refine ⟨found,pass,raw,a.input.valid.child (List.mem_of_getElem? pos) ?_⟩
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    generalize (ExpressionCoverage.script r opts n).cfg.strict = b <;> cases b <;> cases x <;> rfl

def Solved (r : Realm) (opts : Options) (n : Node) (path : List Nat)
    (legacy : Bool) (nt : NT) (x : Node) : Prop :=
  ∃ p, compile r opts x path (config r (base r) n) false = .ok p ∧
    Item r opts (config r (base r) n) legacy (ForOfAudit.role (.call nt)) x p

theorem At.whereIs (a : At r opts n path k x) : Within n x := ⟨_,a.found⟩

theorem At.visit (a : At r opts n path k x)
    (ok : Accepted .script (sourceFeatures r opts) src n) (clean : ExpressionCoverage.Script.Supply r opts n) :
    Bindings.Visit r opts n ⟨x,path,false⟩ x path :=
  ⟨a.found,a.same,.self,Bindings.patterns_within (y := x) (s := ⟨x,path,false⟩)
    a.input a.whereIs (BindingPatterns.aligned ok.parsed (.self _))
    (fun _ here => clean.typed here (by decide) (by decide))⟩

end Ecma262.Runtime.StatementAudit.ForLoops
