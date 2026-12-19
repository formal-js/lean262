module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Base
public import Ecma262.Runtime.StatementAudit.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries
open Grammar SourceAgreement.Localization.Layouts StrictMode Declarations
open DeclarationAudit (listNT entryNT Entries names)
open StatementAudit hiding Site
open ScriptSyntax
open StatementAudit.Bindings (projected VariableNames)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {root x y : Node} {k : NT} {ts a b : Stream}
    {ρ σ : Env} {xs ys : List Node} {v : Bool}

/-- Parameter flags and the occurrence address enter from the actual
parsed source. The compiler path is allowed to change at closure creation. -/
structure Site (ctx : Context) (root x : Node) : Prop where
  supply : ParameterOperands.Supply ctx root
  here : Within root x
  valid : Valid ctx x

def levels := [NT.StatementListItem,.Statement,.Declaration,.VariableStatement,
  .LexicalDeclaration,.VariableDeclarationList,.BindingList,.VariableDeclaration,
  .LexicalBinding,.UsingDeclaration,.AwaitUsingDeclaration]

theorem Site.child (s : Site ctx root (.production k ts ρ xs))
    (level : k ∈ levels) (mem : y ∈ xs) : Site ctx root y := by
  refine ⟨s.supply,(s.here.child mem).position,s.valid.child mem ?_⟩
  intro rest
  have code (j : NT) : functionCode k j = false := by
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
    rcases level with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have eq : mode ctx.cfg.strict (.production k ts ρ xs) = ctx.cfg.strict ∧
      pendingArrow (.production k ts ρ xs) y = false := by
    simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at level
    rcases level with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases ctx.cfg.strict <;> exact ⟨rfl,rfl⟩
  have off : entersStrictFunction (.production k ts ρ xs) y = false := by
    unfold entersStrictFunction
    cases y.symbol <;> simp [Node.symbol,code]
  simp [eq.1,eq.2,childStrict,off]

theorem Site.input (s : Site ctx root (.production k ts ρ xs)) :
    Input ctx k (.production k ts ρ xs) := ⟨s.supply.grammar s.here,s.valid⟩

theorem Site.ready (s : Site ctx root x) : StatementAudit.BindingPatterns.Ready ctx root :=
  StatementAudit.BindingPatterns.Ready.of_smaller s.supply.strict s.supply.agree s.supply.smaller

theorem Site.id (s : Site ctx root (.production .BindingIdentifier ts ρ xs))
     (path : List Nat) :
    ∃ name, boundNames (.production .BindingIdentifier ts ρ xs) = .ok [name] ∧
    DeclarationAudit.compile ctx.realm ctx.opts ctx.cfg path (.production .BindingIdentifier ts ρ xs) =
      .ok (.name name) :=
  BindingPatterns.identifier s.input s.ready.strict s.here s.ready.aligned path

theorem Site.init (s : Site ctx root (.production .Initializer ts ρ xs))
     (path : List Nat) :
    ∃ e, DeclarationAudit.compile ctx.realm ctx.opts ctx.cfg path (.production .Initializer ts ρ xs) =
      .ok (.expr e) := by
  obtain ⟨_,done,out⟩ := BindingPatterns.build s.input (by decide) s.here s.ready path
  cases out with
  | init => exact ⟨_,done⟩

theorem entry
    (s : Site ctx root (.production (entryNT v) ts ρ xs)) (path : List Nat) :
    ∃ items, Entries ctx.realm ctx.opts ctx.cfg path v (.production (entryNT v) ts ρ xs) items := by
  obtain ⟨row,k,h⟩ := projected s.input.generated (by cases v <;> decide)
  have table : rows ctx.grammar (entryNT v) = [
      [.call .BindingIdentifier DeclarationAudit.idParams],
      [.call .BindingIdentifier DeclarationAudit.idParams,.call .Initializer DeclarationAudit.params],
      [.call .BindingPattern DeclarationAudit.idParams,.call .Initializer DeclarationAudit.params]] := by
    cases v <;> rfl
  change row ∈ rows ctx.grammar (entryNT v) at k
  rw [table] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl
  · cases h with
    | call _ z =>
      cases z
      obtain ⟨_,names,code⟩ := (s.child (by cases v <;> decide) (.head _)).id (0::path)
      exact ⟨_,DeclarationAudit.bare_identifier names code⟩
  · cases h with
    | call _ more =>
      cases more with
      | call _ z =>
        cases z
        obtain ⟨_,names,code⟩ := (s.child (by cases v <;> decide) (.head _)).id (0::path)
        obtain ⟨_,init⟩ := (s.child (by cases v <;> decide) (.tail _ (.head _))).init (1::path)
        exact ⟨_,DeclarationAudit.initialized_identifier names code init⟩
  · cases h with
    | call _ more =>
      cases more with
      | call _ z =>
        cases z
        have a := s.child (by cases v <;> decide) (.head _)
        obtain ⟨_,bound,code⟩ := BindingPatterns.patternWithin a.input a.here s.ready (0::path)
        obtain ⟨_,init⟩ := (s.child (by cases v <;> decide) (.tail _ (.head _))).init (1::path)
        exact ⟨_,DeclarationAudit.initialized_pattern bound code init⟩

variable {items more : BindingList} {comma : Stream} {τ : Env}

theorem entries {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (s : Site ctx root (.production (listNT v) ts ρ xs)) (path : List Nat) :
    ∃ items, Entries ctx.realm ctx.opts ctx.cfg path v (.production (listNT v) ts ρ xs) items ∧
      VariableNames v (.production (listNT v) ts ρ xs) items := by
  obtain ⟨row,k,h⟩ := projected s.input.generated (by cases v <;> decide)
  let args := if v then DeclarationAudit.params else DeclarationAudit.bindingParams
  have table : rows ctx.grammar (listNT v) = [
      [.call (entryNT v) args],
      [.call (listNT v) args,.word [44],.call (entryNT v) args]] := by cases v <;> rfl
  change row ∈ rows ctx.grammar (listNT v) at k
  rw [table] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl
  · cases h with
    | call _ z =>
      cases z
      obtain ⟨_,done⟩ := entry (s.child (by cases v <;> decide) (.head _)) (0::path)
      exact ⟨_,done.single,Ecma262.Runtime.StatementAudit.Bindings.singleScope done.bound⟩
  · cases h with
    | call _ more =>
      cases more with
      | word _ more =>
        cases more with
        | call _ z =>
          cases z
          obtain ⟨_,prev,scope⟩ := entries (s.child (by cases v <;> decide) (.head _)) (0::path)
          obtain ⟨_,last⟩ := entry (s.child (by cases v <;> decide) (.tail _ (.tail _ (.head _)))) (2::path)
          exact ⟨_,prev.append last,Ecma262.Runtime.StatementAudit.Bindings.appendScope scope last.bound⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.StaticSeries
