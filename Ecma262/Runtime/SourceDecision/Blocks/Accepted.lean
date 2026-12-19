module

public import Ecma262.Runtime.SourceDecision.Blocks.Punctuation

@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI Grammar.Declarations SourceCode Conformance
open SourceTranslation SourceAgreement SourceAgreement.Blocks

variable {n : Node} {f : Features} {src : Source}

/-- The syntactic class is independent of any given realm. A realm
lets us reuse the block compilation invariant about lexical scopes. -/
theorem plainItem (r : Realm) (item : BlockItem n) : Plain n := by
  induction item using BlockItem.rec (motive_1 := fun xs _ => ∀ x ∈ xs, Plain x) with
  | nil _ mem => cases mem
  | snoc _ _ pre last _ mem =>
    cases List.mem_singleton.mp mem
    apply Plain.parent (by decide) (by decide)
    rw [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨pre,last⟩
  | empty =>
    exact .one (by decide) (by decide) (.one (by decide) (by decide)
      (.one (by decide) (by decide) .terminal))
  | block body inner =>
    apply Plain.one (by decide) (by decide)
    apply Plain.one (by decide) (by decide)
    apply Plain.one (by decide) (by decide)
    apply Plain.production (by decide) (fun _ => (body.ready r {}).scope)
    rw [List.forall_mem_append,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨⟨.terminal,inner⟩,.terminal⟩

theorem plainList (r : Realm) (items : BlockList [n]) : Plain n ∧ scopes n = .ok (.same {}) := by
  have all {xs} (ok : BlockList xs) : ∀ x ∈ xs, Plain x := by
    induction ok using BlockList.rec (motive_2 := fun n _ => Plain n) with
    | nil => simp
    | snoc _ _ pre last =>
      rw [List.forall_mem_singleton]
      apply Plain.parent (by decide) (by decide)
      rw [List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨pre,last⟩
    | empty => exact plainItem r .empty
    | block body _ => exact plainItem r (.block body)
  refine ⟨all items n (.head _),?_⟩
  cases items.ready r {} with | body _ _ scope _ => exact scope

theorem moduleList (r : Realm) (items : ModuleBlocks n) :
    Plain n ∧ scopes n = .ok (.same {}) := by
  have leaf {x} (item : BlockItem x) : scopes x = .ok (.same {}) := by
    cases item with
    | empty => rfl
    | block body => exact ((body.ready r {}).block).scopes
  induction items with
  | first item =>
    refine ⟨.one (by decide) (by decide) (.one (by decide) (by decide) (plainItem r item)),?_⟩
    have sub := leaf item
    unfold scopes at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.fold,Node.foldChildren,Node.foldChildren,sub]
    cases item <;> rfl
  | more prev item ih =>
    obtain ⟨pre,scope⟩ := ih
    refine ⟨.parent (by decide) (by decide) ?_,?_⟩
    · rw [List.forall_mem_cons,List.forall_mem_singleton]
      exact ⟨pre,.one (by decide) (by decide) (plainItem r item)⟩
    · have sub := leaf item
      unfold scopes at *
      rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,scope,
        Node.fold,Node.foldChildren,Node.foldChildren,sub]
      cases prev <;> cases item <;> rfl

theorem topScript (r : Realm) (form : ScriptBlocks n) (marks : Marks n) :
    Plain n ∧ checkTopLevel .script n = .ok () := by
  cases form with
  | empty => exact ⟨.parent (by decide) (by decide) (by simp),rfl⟩
  | @body ts e us u list items =>
    obtain ⟨ok,scope⟩ := plainList r items
    let body := Node.production .ScriptBody us u [list]
    have inner : Plain body := .one (by decide) (by decide) ok
    refine ⟨.one (by decide) (by decide) inner,?_⟩
    have checks : checkScope body = .ok () := by
      have eq : scopes body = .ok (.same {}) := by
        unfold body scopes at *
        rw [Node.fold,Node.foldChildren,Node.foldChildren,scope]
        cases items <;> rfl
      unfold checkScope lexicallyDeclaredNames varDeclaredNames
      rw [eq]
      rfl
    have noSuper := Marks.absent inner (marks.child (.head _) rfl)
    have noNew := (inner.neutral.contains .NewTarget (by decide)).2
    have priv := inner.neutral.privateValid
    unfold body at *
    simp only [checkTopLevel,checks,noSuper,noNew,priv]
    rfl

theorem topModule (r : Realm) (form : ModuleForm n) (marks : Marks n) :
    Plain n ∧ checkTopLevel .module n = .ok () := by
  cases form with
  | empty => exact ⟨.parent (by decide) (by decide) (by simp),rfl⟩
  | @body ts e us u list items =>
    obtain ⟨ok,scope⟩ := moduleList r items
    let body := Node.production .ModuleBody us u [list]
    have inner : Plain body := .one (by decide) (by decide) ok
    refine ⟨.one (by decide) (by decide) inner,?_⟩
    have eq : scopes body = .ok (.same {}) := by
      unfold body scopes at *
      rw [Node.fold,Node.foldChildren,Node.foldChildren,scope]
      cases items <;> rfl
    have modules : moduleSyntax (.production .Module ts e [body]) = .ok {} :=
      Module.entries (.body items.items)
    have noSuper := Marks.absent inner (marks.child (.head _) rfl)
    have noNew := (inner.neutral.contains .NewTarget (by decide)).2
    have priv := inner.neutral.privateValid
    unfold body at *
    simp only [checkTopLevel,modules,lexicallyDeclaredNames,varDeclaredNames,eq,noSuper,noNew,priv]
    rfl

theorem accepted (parsed : RefinedText (entry.config f) entry.goal [] src n)
    (ok : Plain n) (top : checkTopLevel entry n = .ok ()) : Accepted entry f src n := by
  apply (passes_iff _ _ 0 _ _).mp
  refine ⟨parsed,?_⟩
  simp only [passes,check,checkMode,ok.checked parsed.complete,top,ok.noPatterns]
  rfl

theorem scriptAccepted (r : Realm)
    (parsed : RefinedText (Entry.script.config f) .Script [] src n) (ok : punctuation n.span) :
    Accepted .script f src n :=
  (topScript r (scriptForm parsed.text ok) (.from_text parsed.text ok)).elim (accepted parsed)

theorem moduleAccepted (r : Realm)
    (parsed : RefinedText (Entry.module.config f) .Module [] src n) (ok : punctuation n.span) :
    Accepted .module f src n :=
  (topModule r (moduleForm parsed.text ok) (.from_text parsed.text ok)).elim (accepted parsed)

theorem accept_parse (r : Realm) (ok : Within src) (entry : Entry)
    (kind : entry = .script ∨ entry = .module) :
    Accepted entry f src n ↔ RefinedText (entry.config f) entry.goal [] src n := by
  refine ⟨Accepted.parsed,fun p => ?_⟩
  rcases kind with rfl | rfl
  · exact scriptAccepted r p (from_source rfl p.text ok)
  · exact moduleAccepted r p (from_source rfl p.text ok)

end Ecma262.Runtime.SourceDecision.Blocks
