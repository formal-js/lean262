module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Static

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes
open Grammar
open StatementAudit (Called)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {ctx : Context} {n x : Node} {ts : Stream} {ρ : Env} {xs : List Node}

def NoMembers (root : Node) := ∀ k ∈ memberKinds, root.contains k = false

def Semicolon (e : Node) :=
  ∃ ts ρ w, e = .production .ClassElement ts ρ [.terminal w] ∧ spelling w = [59]

theorem semicolon {c : Config} (absent : NoMembers n)
    (loc : Within n (.production .ClassElement ts ρ xs))
    (gen : Called c (.production .ClassElement ts ρ xs)) :
    Semicolon (.production .ClassElement ts ρ xs) := by
  have forbid {k : NT} {y : Node} (sub : y ∈ xs) (kind : k ∈ memberKinds) (tag : y.symbol = some k) :
      False := Bool.noConfusion ((absent _ kind).symm.trans ((loc.child sub).position.contains tag))
  obtain ⟨r,mem,fit⟩ := row (retained gen) (.inr rfl)
  change r ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases fit with | call _ _ => exact (forbid (.head _) (k := .MethodDefinition) (by decide) rfl).elim
  · cases fit with | word _ more =>
    cases more with | call _ _ => exact (forbid (.tail _ (.head _)) (k := .MethodDefinition) (by decide) rfl).elim
  · cases fit with | call _ _ => exact (forbid (.head _) (k := .FieldDefinition) (by decide) rfl).elim
  · cases fit with | word _ more =>
    cases more with | call _ _ => exact (forbid (.tail _ (.head _)) (k := .FieldDefinition) (by decide) rfl).elim
  · cases fit with | call _ _ => exact (forbid (.head _) (k := .ClassStaticBlock) (by decide) rfl).elim
  · cases fit with | word text z =>
    cases z
    exact ⟨_,_,_,rfl,text⟩

theorem only_semicolons {c : Config} {ts : Stream} {ρ : Env} {xs : List Node}
    (absent : NoMembers n) (loc : Within n (.production .ClassElementList ts ρ xs))
    (gen : Called c (.production .ClassElementList ts ρ xs)) :
    ∀ e ∈ classElements (.production .ClassElementList ts ρ xs), Semicolon e := by
  rcases StatementAudit.Classes.elements gen with one|more
  · cases one with | call sub z =>
    cases z
    have last := semicolon absent (loc.child (.head _)).position sub
    intro e mem
    change e ∈ [_] at mem
    cases List.mem_singleton.mp mem
    exact last
  · cases more with | call prev rest =>
    cases rest with | call sub z =>
    cases z
    have last := semicolon absent (loc.child (.tail _ (.head _))).position sub
    have earlier := only_semicolons absent (loc.child (.head _)).position prev
    intro e mem
    simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.mem_append,List.mem_singleton] at mem
    rcases mem with before|rfl
    · exact earlier _ before
    · exact last
termination_by sizeOf xs
decreasing_by subst_vars; simp; omega

open Grammar.Classes (privateBinding propertyName)

theorem properties (es : List Node) (h : ∀ e ∈ es, Semicolon e) :
    es.filterMap (fun e => if isStatic e then none else propertyName e) = [] ∧
    es.filterMap privateBinding = [] ∧ es.all validClassElement = true ∧
    es.find? (fun e => classElementKind e == .constructorMethod) = none := by
  induction es with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨keys,priv,elems,ctor⟩ := ih (fun _ m => h _ (.tail _ m))
    obtain ⟨u,σ,w,rfl,semi⟩ := h e (.head _)
    have off : isStatic (.production .ClassElement u σ [.terminal w]) = false := by
      change (spelling w == [115,116,97,116,105,99]) = false
      rw [semi]
      rfl
    have good : validClassElement (.production .ClassElement u σ [.terminal w]) = true := by
      unfold validClassElement
      rw [off]
      rfl
    simp only [List.filterMap_cons,off,keys,priv,List.all_cons,good,elems,List.find?_cons,ctor]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem body_valid {c : Config} (absent : NoMembers n)
    (loc : Within n (.production .ClassBody ts ρ xs)) (gen : Called c (.production .ClassBody ts ρ xs)) :
    validClassBody (.production .ClassBody ts ρ xs) = true ∧
      constructorMethod (.production .ClassBody ts ρ xs) = none := by
  cases StatementAudit.Classes.body gen with | call list z =>
  cases z
  have earlier := only_semicolons absent (loc.child (.head _)).position list
  rename_i u ys
  have body : ∀ e ∈ classElements (.production .ClassBody ts ρ [.production .ClassElementList u (StatementAudit.Classes.env c ρ) ys]), Semicolon e := by
    simp only [classElements,Node.fold,Node.foldChildren,Node.symbol,List.flatten_cons,
      List.flatten_nil,List.append_nil] at earlier ⊢
    exact earlier
  obtain ⟨keys,priv,elems,ctor⟩ := properties _ body
  refine ⟨?_,ctor⟩
  simp only [validClassBody,prototypeKeys,keys,priv,elems]
  rfl

/-- Class bodies consisting entirely of empty elements pass the private
binding, constructor, direct-super and individual element checks. -/
theorem checked_semicolons (absent : NoMembers n) : Checked ctx n := by
  intro ts ρ xs mem gen
  have loc := (child mem).position
  rcases StatementAudit.Classes.tail gen with empty|plain|baseOnly|both
  · cases empty with | word a =>
    cases a with | word z =>
    cases z
    rfl
  · cases plain with | word a =>
    cases a with | call inner rest =>
    cases rest with | word z =>
    cases z
    obtain ⟨body,ctor⟩ := body_valid absent (loc.child (.tail _ (.head _))).position inner
    change (validClassBody _ && (false || !(constructorMethod _).any classHasDirectSuper)) = true
    rw [body,ctor]
    rfl
  · cases baseOnly with | call _ a =>
    cases a with | word rest =>
    cases rest with | word z =>
    cases z
    rfl
  · cases both with | call _ a =>
    cases a with | word rest =>
    cases rest with | call inner last =>
    cases last with | word z =>
    cases z
    obtain ⟨body,ctor⟩ := body_valid absent (loc.child (.tail _ (.tail _ (.head _)))).position inner
    change (validClassBody _ && true) = true
    rw [body]
    rfl

end Ecma262.Runtime.ExpressionCoverage.Classes
