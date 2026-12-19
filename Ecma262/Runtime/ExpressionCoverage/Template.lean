module

public import Ecma262.Runtime.LiteralBounds.Templates
public import Ecma262.Runtime.ExpressionCoverage.TemplateCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Templates
open Grammar ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {ctx : Context} {ts : Stream} {ρ : Env} {xs : List Node} {subs : List IR.Exp}

/-- The exact compiled substitutions in source order and the number
of literal components used to construct the template object. -/
structure Certificate (ctx : Context) (node : Node) (path : List Nat)
    (subs : List IR.Exp) : Prop where
  ordered : Aligned ctx node path (templateExpressions node) subs
  width : (templateTokens node).length = subs.length + 1
  limit : subs.length + 1 < 2^32

theorem Substitution.mem {n x : Node} (h : Substitution n x) (p : Input ctx .Expression x) :
    x ∈ templateExpressions n := by
  induction h with
  | direct level mem _ =>
    rw [expressions level]
    refine List.mem_flatMap.mpr ⟨_,mem,?_⟩
    obtain ⟨_,_,_,rfl⟩ := p.shape
    exact .head _
  | nested level mem _ ih =>
    rw [expressions level]
    exact List.mem_flatMap.mpr ⟨_,mem,ih p⟩

theorem children_of_list {n : Node} (typed : ∀ x ∈ templateExpressions n, Typed ctx x) :
    Children ctx n := fun x h p => typed x (h.mem p)

theorem support (p : Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs))
    (children : Children ctx (.production .TemplateLiteral ts ρ xs)) (path : List Nat) (tail : Bool) :
    ∃ subs, compile ctx.realm ctx.opts (.production .TemplateLiteral ts ρ xs) path ctx.cfg tail =
      .ok (output (.production .TemplateLiteral ts ρ xs) path subs) ∧
      Certificate ctx (.production .TemplateLiteral ts ρ xs) path subs := by
  have h := deriveTree p (by decide) children
  obtain ⟨subs,compiled,ordered⟩ := h.translated path tail
  have width := h.width
  rw [ordered.length] at width
  refine ⟨subs,compiled,ordered,width,?_⟩
  exact width ▸ (bounds p).1

theorem tagged (p : Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs))
    (tag : ρ .Tagged = true) (children : Children ctx (.production .TemplateLiteral ts ρ xs)) :
    TemplateReady ctx (.production .TemplateLiteral ts ρ xs) := by
  intro path
  obtain ⟨subs,compiled,_⟩ := support p children path false
  exact ⟨subs,by simpa only [output,tag,ite_true] using compiled⟩

theorem untagged (p : Input ctx .TemplateLiteral (.production .TemplateLiteral ts ρ xs))
    (tag : ρ .Tagged = false) (children : Children ctx (.production .TemplateLiteral ts ρ xs)) :
    Typed ctx (.production .TemplateLiteral ts ρ xs) := by
  intro path tail
  obtain ⟨subs,compiled,_⟩ := support p children path tail
  refine ⟨value (.production .TemplateLiteral ts ρ xs) subs,?_,?_⟩
  case refine_2 =>
    have h := deriveTree p (by decide) children
    cases h <;> exact ⟨rfl,rfl,rfl⟩
  simpa only [output,tag,Bool.false_eq_true,ite_false] using compiled

end Ecma262.Runtime.ExpressionCoverage.Templates

namespace Ecma262.Runtime.ExpressionCoverage.Templates.Certificate
open Grammar

variable {ctx : Context} {n : Node} {path : List Nat} {subs : List IR.Exp}

theorem strings (cert : Certificate ctx n path subs)
    (got : templateStrings n raw = some result) :
    result.length = subs.length + 1 ∧ result.length < 2^32 := by
  rw [templateStrings_length n raw got,cert.width]
  exact ⟨rfl,cert.limit⟩

/-- On a cache miss the runtime needs both projections to be representable.
The Array length bound then follows from the checked TemplateLiteral. -/
theorem parts (cert : Certificate ctx n path subs) (got : templateParts n = some result) :
    result.length = subs.length + 1 ∧ result.length < 2^32 := by
  have len := (LiteralBounds.length_and_escapes (ts := templateTokens n) got).1.symm
  rw [len,cert.width]
  exact ⟨rfl,cert.limit⟩

private theorem pair {tokens : List Node} (len : tokens.length = subs.length + 1) :
    ∃ middle : List (Node × IR.Exp), ∃ last,
      tokens = middle.map Prod.fst ++ [last] ∧ subs = middle.map Prod.snd := by
  induction subs generalizing tokens with
  | nil =>
    obtain ⟨last,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨[],last,rfl,rfl⟩
  | cons e es ih =>
    cases tokens with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨middle,last,h,rfl⟩ := ih (tokens := ts) (Nat.succ.inj len)
      exact ⟨(t,e)::middle,last,by simp [h],rfl⟩

/-- This is the decomposition used by TemplateAudit.untagged. Neither its
head, its last token nor its matched middle list is an extra premise. -/
theorem split (cert : Certificate ctx n path subs) :
    (∃ t, templateTokens n = [t] ∧ subs = []) ∨
    (∃ head first, ∃ middle : List (Node × IR.Exp), ∃ last,
      templateTokens n = head :: (middle.map Prod.fst ++ [last]) ∧
      subs = first :: middle.map Prod.snd) := by
  have len := cert.width
  cases subs with
  | nil =>
    obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp len
    exact .inl ⟨t,ht,rfl⟩
  | cons e es =>
    cases h : templateTokens n with
    | nil => rw [h] at len; contradiction
    | cons t ts =>
      rw [h] at len
      obtain ⟨middle,last,rest,eq⟩ := pair (tokens := ts) (subs := es) (Nat.succ.inj len)
      exact .inr ⟨t,e,middle,last,by rw [rest],by rw [eq]⟩

end Ecma262.Runtime.ExpressionCoverage.Templates.Certificate
