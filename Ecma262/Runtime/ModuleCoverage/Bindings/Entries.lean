module

public import Ecma262.Runtime.ModuleCoverage.Expressions
public import Ecma262.Runtime.StatementAudit.BindingPatterns

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Bindings
open Grammar SourceCode ScriptSyntax SourceAgreement.Localization.Layouts
open StatementAudit.Bindings (Retained Row projected symbols)
open DeclarationAudit (listNT entryNT Entries)
open ExpressionCoverage (Within Input)
open StatementAudit hiding Site
open Expressions (context)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {n x top : Node} {src : Source}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat} {v : Bool}

/-- Positions in the accepted module are distinct from compiler paths.
An export can strip the wrapper and compile at the item index. -/
structure Site (r : Realm) (opts : Options) (n top x : Node) : Prop where
  origin : Within n top
  here : Within top x
  ready : BindingPatterns.Ready (context r opts) top

theorem Site.child (s : Site r opts n top x) (mem : y ∈ x.children) :
    Site r opts n top y := ⟨s.origin,(s.here.child mem).position,s.ready⟩

theorem Site.input (s : Site r opts n top (.production k ts ρ xs))
    (ok : Accepted .module (sourceFeatures r opts) src n) :
    Input (context r opts) k (.production k ts ρ xs) := by
  obtain ⟨_,found⟩ := s.origin.trans s.here
  exact Expressions.input ok found

theorem Site.id (s : Site r opts n top (.production .BindingIdentifier ts ρ xs))
    (ok : Accepted .module (sourceFeatures r opts) src n) (path : List Nat) :
    ∃ name, boundNames (.production .BindingIdentifier ts ρ xs) = .ok [name] ∧
    DeclarationAudit.compile r opts (ModuleBody.cfg r) path (.production .BindingIdentifier ts ρ xs) =
      .ok (.name name) :=
  BindingPatterns.identifier (s.input ok) s.ready.strict s.here s.ready.aligned path

theorem Site.init (s : Site r opts n top (.production .Initializer ts ρ xs))
    (ok : Accepted .module (sourceFeatures r opts) src n) (path : List Nat) :
    ∃ e, DeclarationAudit.compile r opts (ModuleBody.cfg r) path (.production .Initializer ts ρ xs) =
      .ok (.expr e) := by
  obtain ⟨_,done,out⟩ := BindingPatterns.build (s.input ok) (by decide) s.here s.ready path
  cases out with
  | init => exact ⟨_,done⟩

theorem entry (ok : Accepted .module (sourceFeatures r opts) src n)
    (s : Site r opts n top (.production (entryNT v) ts ρ xs)) (path : List Nat) :
    ∃ items, Entries r opts (ModuleBody.cfg r) path v (.production (entryNT v) ts ρ xs) items := by
  obtain ⟨row,k,h⟩ := projected (s.input ok).generated (by cases v <;> decide)
  have table : rows (ModuleBody.cfg r) (entryNT v) = [
      [.call .BindingIdentifier DeclarationAudit.idParams],
      [.call .BindingIdentifier DeclarationAudit.idParams,.call .Initializer DeclarationAudit.params],
      [.call .BindingPattern DeclarationAudit.idParams,.call .Initializer DeclarationAudit.params]] := by
    cases v <;> rfl
  change row ∈ rows (ModuleBody.cfg r) (entryNT v) at k
  rw [table] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl
  · cases h with
    | call _ z =>
      cases z
      obtain ⟨_,names,code⟩ := (s.child (.head _)).id ok (0::path)
      exact ⟨_,DeclarationAudit.bare_identifier names code⟩
  · cases h with
    | call _ more =>
      cases more with
      | call _ z =>
        cases z
        obtain ⟨_,names,code⟩ := (s.child (.head _)).id ok (0::path)
        obtain ⟨_,init⟩ := (s.child (.tail _ (.head _))).init ok (1::path)
        exact ⟨_,DeclarationAudit.initialized_identifier names code init⟩
  · cases h with
    | call _ more =>
      cases more with
      | call _ z =>
        cases z
        have a := s.child (.head _)
        obtain ⟨_,bound,code⟩ := BindingPatterns.patternWithin (a.input ok) a.here s.ready (0::path)
        obtain ⟨_,init⟩ := (s.child (.tail _ (.head _))).init ok (1::path)
        exact ⟨_,DeclarationAudit.initialized_pattern bound code init⟩

theorem entries {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
    (ok : Accepted .module (sourceFeatures r opts) src n)
    (s : Site r opts n top (.production (listNT v) ts ρ xs)) (path : List Nat) :
    ∃ items, Entries r opts (ModuleBody.cfg r) path v (.production (listNT v) ts ρ xs) items := by
  obtain ⟨row,k,h⟩ := projected (s.input ok).generated (by cases v <;> decide)
  let args := if v then DeclarationAudit.params else DeclarationAudit.bindingParams
  have table : rows (ModuleBody.cfg r) (listNT v) = [
      [.call (entryNT v) args],
      [.call (listNT v) args,.word [44],.call (entryNT v) args]] := by cases v <;> rfl
  change row ∈ rows (ModuleBody.cfg r) (listNT v) at k
  rw [table] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl
  · cases h with
    | call _ z =>
      cases z
      obtain ⟨_,done⟩ := entry ok (s.child (.head _)) (0::path)
      exact ⟨_,done.single⟩
  · cases h with
    | call _ more =>
      cases more with
      | word _ more =>
        cases more with
        | call _ z =>
          cases z
          obtain ⟨_,prev⟩ := entries ok (s.child (.head _)) (0::path)
          obtain ⟨_,last⟩ := entry ok (s.child (.tail _ (.tail _ (.head _)))) (2::path)
          exact ⟨_,prev.append last⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.ModuleCoverage.Bindings
