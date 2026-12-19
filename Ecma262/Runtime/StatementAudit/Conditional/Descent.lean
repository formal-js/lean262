module

public import Ecma262.Runtime.StatementAudit.Conditional

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode LabelAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {cfg c : Config} {n y x : Node} {root s t : Site}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {path : List Nat} {k : NT} {i : Nat}

/-- The exact arm token position and the grammar chain down to a leaf. -/
structure Step (r : Realm) (n : Node) (s : Site) (i : Nat) (x : Node) (t : Site) : Prop where
  position : i = 4 ∨ i = 6
  visit : Visit r n s i x
  focus : Focus (base r) .Statement x (i::s.path) false t
  origin : Origin (base r) t.tree

theorem descend (site : Target r n s) (pos : i = 4 ∨ i = 6)
    (v : Visit r n s i (.production .Statement ts ρ xs)) :
    ∃ t, Step r n s i (.production .Statement ts ρ xs) t := by
  obtain ⟨_,_,_,leaf⟩ := site.production
  have m := List.mem_of_getElem? v.child
  rw [leaf] at m
  have noReturn := off site leaf m
  obtain ⟨u,rest,ns,z,marks,p,refined,e⟩ := (v.original.origin noReturn (by decide)).invert
  have ch : Chain (base r) (Origin (base r)) .Statement (.production .Statement ts ρ xs) := by
    rw [e]
    exact (generated (.inl (by decide)) p ⟨noReturn,by decide⟩).restored refined marks
  obtain ⟨_,f⟩ := focus ch (i::s.path) false
  exact ⟨_,pos,v,f,f.evidence ch⟩

theorem Step.here (p : Step r n s i x t) :
    AnnexC.occurrence n t.path.reverse = some t.tree ∧ Inherit n t.path t.tree :=
  ⟨p.focus.found p.visit.found,p.focus.inherit_mode p.visit.inherited⟩

theorem Step.nested (p : Step r n s i x t) (kind : t.tree.symbol = some .IfStatement) :
    Target r n t := ⟨p.origin,kind,p.here.1,p.here.2⟩

theorem Step.smaller (p : Step r n s i x t) : sizeOf t.tree < sizeOf s.tree := by
  have m := List.sizeOf_lt_of_mem (List.mem_of_getElem? p.visit.child)
  have sub := Nat.lt_of_le_of_lt (Ecma262.Runtime.StatementAudit.Focus.size_le p.focus) m
  cases eq : s.tree <;> rw [eq] at sub <;> simp [Node.children] at sub ⊢ <;> omega

/-- A path to a nested conditional descends exclusively through
statement arms of prior conditionals. It never enters a nested function. -/
inductive Below (r : Realm) (n : Node) (root : Site) : Site → Prop where
  | top : Below r n root root
  | more {s t : Site} {i : Nat} {x : Node} (up : Below r n root s) (p : Step r n s i x t)
      (kind : t.tree.symbol = some .IfStatement) : Below r n root t

theorem Below.target (h : Below r n root s) (start : Target r n root) : Target r n s := by
  cases h with
  | top => exact start
  | more _ p kind => exact p.nested kind

private theorem Step.seen (p : Step r n s i x t)
    (q : Labels.Check) (which : q = .nesting ∨ q = .breaks)
    (seen : Reach q {} n {} s.tree) (kind : s.tree.symbol = some .IfStatement)
    (sym : t.tree.symbol = some k) (m : k ∈ immediate) : Reach q {} n {} t.tree := by
  have via := Reach.step seen (inner := {}) (by
    rcases which with rfl|rfl <;> simp [LabelAudit.route,kind,Labels.illegalBody,Scope.clear])
    (List.mem_of_getElem? p.visit.child)
  obtain ⟨_,_,_,eq⟩ := p.focus.actual sym
  rw [eq]
  cases p.focus.immediatePath m eq with
  | base => contradiction
  | stmt =>
    apply Reach.step via _ (.head _)
    simp [LabelAudit.route,Node.symbol,Node.children,Scope.clear]

private theorem Below.seen (h : Below r n root s) (req : Request r n y root .IfStatement)
    (q : Labels.Check) (which : q = .nesting ∨ q = .breaks) : Reach q {} n {} s.tree := by
  induction h with
  | top =>
    have sym := req.tag
    obtain ⟨_,_,_,_,_,_,rfl,d,p⟩ := req.direct
    exact d.to_leaf p (by decide) sym q
  | more up p kind ih =>
    exact p.seen q which ih (up.target (Conditional.target req)).tag kind (by decide)

/-- Neither form of the conditional introduces a label, loop, or switch.
A break or continue at a leaf reached this way is always an early error. -/
theorem noJumps (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y root .IfStatement) (h : Below r n root s)
    (p : Step r n s i x t) (sym : t.tree.symbol = some k) :
    k ≠ .ContinueStatement ∧ k ≠ .BreakStatement ∧ k ≠ .ReturnStatement := by
  obtain ⟨_,_,_,_,_,_,rfl,_,_⟩ := req.direct
  have clean := (clean_iff _ _).mp (labels_checked ok)
  have seen := fun (q : Labels.Check) (which : q = .nesting ∨ q = .breaks) =>
    p.seen q which (h.seen req q which) (h.target (Conditional.target req)).tag sym
  refine ⟨?_,?_,fun eq => p.origin.no_return (by rw [sym,eq])⟩
  · rintro rfl
    have impossible := clean.continueNested (seen _ (.inl rfl) (by decide)) sym
    contradiction
  · rintro rfl
    have inside := seen _ (.inl rfl) (by decide)
    cases label : t.tree.children.find? (·.symbol == some .LabelIdentifier) with
    | none =>
      rcases clean.breakNested inside sym label with impossible|impossible <;> contradiction
    | some idNode =>
      obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some label)
      have tag : idNode.symbol = some .LabelIdentifier := by simpa using List.find?_some label
      obtain ⟨_,value⟩ := label_name ok (occurrence_child p.here.1 pos) tag
      exact (List.not_mem_nil (a := _)) (clean.breakTarget (seen _ (.inr rfl) (by decide)) sym label value)

end Ecma262.Runtime.StatementAudit.Conditional
