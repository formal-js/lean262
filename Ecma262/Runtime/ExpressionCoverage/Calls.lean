module

public import Ecma262.Runtime.ExpressionCoverage.Calls.Results

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Calls
open Grammar ScriptSyntax LoopAudit
open DeclarationAudit (children_cons children_nil)
open StatementAudit.Bindings (Retained)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x : Node} {ts : Stream} {ρ : Env} {xs : List Node} {k : NT}

theorem imports (shape : Form ctx.grammar .ImportCall xs)
    (v : Valid ctx (.production .ImportCall ts ρ xs))
    (children : Direct ctx (.production .ImportCall ts ρ xs)) :
    Typed ctx (.production .ImportCall ts ρ xs) := by
  cases shape
  all_goals intro path tail
  case one kw l r spec =>
    obtain ⟨e,first,_⟩ := child v (by decide) children (by simp) (by decide) spec (2::path) false
    have inputs := children_cons (index := 0) (DeclarationAudit.terminal (ts := kw))
      (children_cons (DeclarationAudit.terminal (ts := l))
      (children_cons first
      (children_cons (DeclarationAudit.terminal (ts := r)) children_nil)))
    have eq := lower (ctx := ctx) (k := .ImportCall) (ts := ts) (ρ := ρ) (tail := tail)
      (by decide) (sequence (by decide) (by simp) inputs) .importWords
    exact ⟨_,eq,rfl,rfl,rfl⟩
  case oneComma kw l sep r spec =>
    obtain ⟨e,first,_⟩ := child v (by decide) children (by simp) (by decide) spec (2::path) false
    have inputs := children_cons (index := 0) (DeclarationAudit.terminal (ts := kw))
      (children_cons (DeclarationAudit.terminal (ts := l))
      (children_cons first
      (children_cons (DeclarationAudit.terminal (ts := sep))
      (children_cons (DeclarationAudit.terminal (ts := r)) children_nil))))
    have eq := lower (ctx := ctx) (k := .ImportCall) (ts := ts) (ρ := ρ) (tail := tail)
      (by decide) (sequence (by decide) (by simp) inputs) .importWords
    exact ⟨_,eq,rfl,rfl,rfl⟩
  case two kw l sep r spec opts =>
    obtain ⟨e,first,_⟩ := child v (by decide) children (by simp) (by decide) spec (2::path) false
    obtain ⟨o,next,_⟩ := child v (by decide) children (by simp) (by decide) opts (4::path) false
    have inputs := children_cons (index := 0) (DeclarationAudit.terminal (ts := kw))
      (children_cons (DeclarationAudit.terminal (ts := l))
      (children_cons first
      (children_cons (DeclarationAudit.terminal (ts := sep))
      (children_cons next
      (children_cons (DeclarationAudit.terminal (ts := r)) children_nil)))))
    have eq := lower (ctx := ctx) (k := .ImportCall) (ts := ts) (ρ := ρ) (tail := tail)
      (by decide) (sequence (by decide) (by simp) inputs) .importWords
    exact ⟨_,eq,rfl,rfl,rfl⟩
  case twoComma kw l sep last r spec opts =>
    obtain ⟨e,first,_⟩ := child v (by decide) children (by simp) (by decide) spec (2::path) false
    obtain ⟨o,next,_⟩ := child v (by decide) children (by simp) (by decide) opts (4::path) false
    have inputs := children_cons (index := 0) (DeclarationAudit.terminal (ts := kw))
      (children_cons (DeclarationAudit.terminal (ts := l))
      (children_cons first
      (children_cons (DeclarationAudit.terminal (ts := sep))
      (children_cons next
      (children_cons (DeclarationAudit.terminal (ts := last))
      (children_cons (DeclarationAudit.terminal (ts := r)) children_nil))))))
    have eq := lower (ctx := ctx) (k := .ImportCall) (ts := ts) (ρ := ρ) (tail := tail)
      (by decide) (sequence (by decide) (by simp) inputs) .importWords
    exact ⟨_,eq,rfl,rfl,rfl⟩

theorem special (kind : k = .SuperCall ∨ k = .ImportCall)
    (ready : Typed ctx (.production k us σ xs)) :
    Typed ctx (.production .CallExpression ts ρ [.production k us σ xs]) := by
  intro path tail
  obtain ⟨e,done,m⟩ := ready (0::path) tail
  refine ⟨_,pass done,?_⟩
  rcases kind with rfl|rfl <;> rcases xs with _|⟨a,_|b⟩ <;> exact ⟨m.target,m.deletion,m.identifier⟩

theorem calls (shape : Form ctx.grammar .CallExpression xs)
    (v : Valid ctx (.production .CallExpression ts ρ xs))
    (children : Ready ctx (.production .CallExpression ts ρ xs)) :
    Typed ctx (.production .CallExpression ts ρ xs) := by
  cases shape with
  | cover gen =>
    have p := (⟨gen,valid_child v (by decide) (.head _)⟩ : Input ctx .CallMemberExpression _)
    have inner := member p (children.member _ (.head _) p)
    obtain ⟨_,_,_,rfl⟩ := p.shape
    exact wrap inner
  | special kind gen =>
    exact special kind (child v (by decide) children.toDirect (.head _)
      (by rcases kind with rfl|rfl <;> decide) gen)
  | recursive gen actual =>
    exact recursive (child v (by decide) children.toDirect (.head _) (by decide) gen)
      (args v (by decide) children.toDirect (.tail _ (.head _)) actual)
  | indexed gen l key r =>
    exact index (child v (by decide) children.toDirect (.head _) (by decide) gen) l
      (child v (by decide) children.toDirect (by simp) (by decide) key) r
  | dotted gen dot kind =>
    have first := child v (by decide) children.toDirect (.head _) (by decide) gen
    rcases kind with rfl|rfl
    · exact named first dot (valid_child v (by decide) (by simp))
    · exact private_field first dot (valid_child v (by decide) (by simp))
  | tagged gen literal on =>
    exact template (child v (by decide) children.toDirect (.head _) (by decide) gen)
      (children.templates _ _ _ (.tail _ (.head _)) on
        ⟨literal,valid_child v (by decide) (.tail _ (.head _))⟩)

theorem typed (p : Input ctx k x) (m : k ∈ kinds) (children : Ready ctx x) : Typed ctx x := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  have shape := grammar p (List.mem_cons_of_mem _ m)
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact calls shape p.valid children
  · cases shape with
    | super w actual =>
      exact super w (args p.valid (by decide) children.toDirect (.tail _ (.head _)) actual)
  · exact imports shape p.valid children.toDirect

end Ecma262.Runtime.ExpressionCoverage.Calls
