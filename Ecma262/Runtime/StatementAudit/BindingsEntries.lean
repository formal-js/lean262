module

public import Ecma262.Runtime.StatementAudit.BindingsReady

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Bindings
open Grammar ASI ScriptSyntax SourceCode SourceAgreement.Localization
open DeclarationAudit (listNT entryNT Entries names)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path : List Nat} {v : Bool}

open Layouts Declarations

def Known (v : Bool) (x : Node) :=
  v = false → ∃ ns, boundNames x = .ok ns

private theorem entry_known
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (atSite : Visit r opts n s (.production (entryNT v) ts ρ xs) path)
    (known : Known v (.production (entryNT v) ts ρ xs)) :
    ∃ ns, boundNames (.production (entryNT v) ts ρ xs) = .ok ns := by
  cases v with
  | false => exact known rfl
  | true =>
    have valid := atSite.checked ok (k := .VariableDeclaration) rfl (by decide)
    change StatementErrors.checkVariable (.production .VariableDeclaration ts ρ xs) = .ok () at valid
    unfold StatementErrors.checkVariable at valid
    split at valid
    all_goals try contradiction
    all_goals
      cases e : boundNames (.production .VariableDeclaration ts ρ xs)
      · change (do let _ ← boundNames (.production .VariableDeclaration ts ρ xs); pure () :
          ModuleResult Unit) = _ at valid
        rw [e] at valid
        contradiction
      · exact ⟨_,e⟩

theorem entry
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (p : Retained c (entryNT v) (.production (entryNT v) ts ρ xs))
    (atSite : Visit r opts n s (.production (entryNT v) ts ρ xs) path)
    (known : Known v (.production (entryNT v) ts ρ xs)) :
    ∃ items, Entries r opts (config r (base r) n) path v (.production (entryNT v) ts ρ xs) items := by
  have m : entryNT v ∈ symbols := by cases v <;> decide
  obtain ⟨ns,bound⟩ := entry_known ok atSite known
  obtain ⟨row,k,h⟩ := projected p m
  have table : rows c (entryNT v) = [
      [.call .BindingIdentifier DeclarationAudit.idParams],
      [.call .BindingIdentifier DeclarationAudit.idParams,.call .Initializer DeclarationAudit.params],
      [.call .BindingPattern DeclarationAudit.idParams,.call .Initializer DeclarationAudit.params]] := by
    cases v <;> rfl
  rw [table] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl
  · cases h with
    | @call as' _ _ _ a σ _ _ z =>
      cases z
      have names : boundNames (.production .BindingIdentifier a σ as') = .ok ns := by
        cases v <;> exact bound
      obtain ⟨name,rfl,translated⟩ := identifier ok (atSite.down (i := 0) m rfl) names
      exact ⟨_,DeclarationAudit.bare_identifier names translated⟩
  · cases h with
    | @call as' _ _ _ a σ _ _ more =>
      cases more with
      | call init z =>
        cases z
        have names : boundNames (.production .BindingIdentifier a σ as') = .ok ns := by
          cases v <;> exact bound
        obtain ⟨name,rfl,translated⟩ := identifier ok (atSite.down (i := 0) m rfl) names
        obtain ⟨_,rhs⟩ := initializer init (atSite.down (i := 1) m rfl)
        exact ⟨_,DeclarationAudit.initialized_identifier names translated rhs⟩
  · cases h with
    | call _ more =>
      cases more with
      | call init z =>
        cases z
        have child := atSite.down (i := 0) m rfl
        obtain ⟨_,names,translated⟩ := child.ready _ _ child.route
        obtain ⟨_,rhs⟩ := initializer init (atSite.down (i := 1) m rfl)
        exact ⟨_,DeclarationAudit.initialized_pattern names translated rhs⟩


/-- The static semantics keep each var declaration as a separate
VarScopedDeclaration. Initializers contribute no names here. -/
def VariableNames (v : Bool) (list : Node) (items : BindingList) :=
  v = true → ∃ ds, scopes list = .ok (.same {variables := ds}) ∧ namesOf ds = .ok (names items)

theorem oneName {node : Node} (bound : boundNames node = .ok ns) :
    namesOf [node] = .ok ns := by
  simp only [namesOf,List.mapM_cons,List.mapM_nil,bound,Bind.bind,Except.bind,pure,Except.pure,
    List.flatten_cons,List.flatten_nil,List.append_nil]

variable {items more : BindingList} {comma : Stream} {τ : Env}

theorem singleScope (bound : boundNames (.production (entryNT v) a σ ys) = .ok (names items)) :
    VariableNames v (.production (listNT v) ts ρ [.production (entryNT v) a σ ys]) items := by
  rintro rfl
  exact ⟨_,rfl,oneName bound⟩

theorem appendScope
    (prev : VariableNames v (.production (listNT v) a σ xs) items)
    (last : boundNames (.production (entryNT v) b τ ys) = .ok (names more)) :
    VariableNames v (.production (listNT v) ts ρ
      [.production (listNT v) a σ xs,.terminal comma,.production (entryNT v) b τ ys]) (items ++ more) := by
  rintro rfl
  obtain ⟨ds,sc,eq⟩ := prev rfl
  refine ⟨ds ++ [.production .VariableDeclaration b τ ys],?_,?_⟩
  · change (show Declarations.Result from do
      return (← scopes (.production (listNT true) a σ xs)).append
        (.same {variables := [.production .VariableDeclaration b τ ys]})) = _
    rw [sc]
    rfl
  · simpa only [names,List.flatMap_append,entryNT,ite_true] using names_append eq (oneName last)

theorem compileEntries {ts : Stream} {ρ : Env} {xs : List Node} {path : List Nat}
    (ok : Accepted .script (sourceFeatures r opts) src n)
    (p : Retained c (listNT v) (.production (listNT v) ts ρ xs))
    (atSite : Visit r opts n s (.production (listNT v) ts ρ xs) path)
    (known : Known v (.production (listNT v) ts ρ xs)) :
    ∃ items, Entries r opts (config r (base r) n) path v (.production (listNT v) ts ρ xs) items ∧
      VariableNames v (.production (listNT v) ts ρ xs) items := by
  have m : listNT v ∈ symbols := by cases v <;> decide
  obtain ⟨row,k,h⟩ := projected p m
  let args := if v then DeclarationAudit.params else DeclarationAudit.bindingParams
  have table : rows c (listNT v) = [
      [.call (entryNT v) args],
      [.call (listNT v) args,.word [44],.call (entryNT v) args]] := by
    cases v <;> rfl
  rw [table] at k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl
  · cases h with
    | call one z =>
      cases z
      obtain ⟨items,translated⟩ := entry ok one (atSite.down (i := 0) m rfl)
        (by rintro rfl; exact known rfl)
      exact ⟨_,translated.single,singleScope translated.bound⟩
  · cases h with
    | @call left _ _ _ a σ _ earlier more =>
      cases more with
      | word word more =>
        cases more with
        | @call right _ _ _ b τ _ last z =>
          cases z
          have parts : Known v (.production (listNT v) a σ left) ∧
              Known v (.production (entryNT v) b τ right) := by
            cases v with
            | true => constructor <;> intro h <;> contradiction
            | false =>
              obtain ⟨_,eq⟩ := known rfl
              change (show ModuleResult (List JSString) from do
                return (← boundNames (.production .BindingList a σ left)) ++
                  (← boundNames (.production .LexicalBinding b τ right))) = _ at eq
              cases u : boundNames (.production .BindingList a σ left) <;> rw [u] at eq <;> try contradiction
              cases w : boundNames (.production .LexicalBinding b τ right) <;> rw [w] at eq <;> try contradiction
              exact ⟨fun _ => ⟨_,u⟩,fun _ => ⟨_,w⟩⟩
          obtain ⟨_,prev,scope⟩ := compileEntries ok earlier (atSite.down (i := 0) m rfl) parts.1
          obtain ⟨_,current⟩ := entry ok last (atSite.down (i := 2) m rfl) parts.2
          exact ⟨_,prev.append current,appendScope scope current.bound⟩
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

end Ecma262.Runtime.StatementAudit.Bindings
