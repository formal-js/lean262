module

public import Ecma262.Runtime.StatementAudit.Targets

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax SourceCode AnnexC LabelAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {nt k : NT}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {s : Site} {path atItem : List Nat}
  {x y n : Node}

theorem Direct.reach (d : Direct x path y atItem) (start : Reach q {} n {} x) :
    Reach q {} n {} y := by
  induction d with
  | first => exact .step start rfl (.head _)
  | prior _ ih => exact ih (.step start rfl (.head _))
  | last => exact .step start rfl (.tail _ (.head _))

theorem ImmediatePath.reach (p : ImmediatePath k ts ρ xs .StatementListItem y)
    (start : Reach q {} n {} y) : Reach q {} n {} (.production k ts ρ xs) := by
  cases p with
  | base => exact start
  | item =>
    have via := Reach.step start (inner := {}) rfl (List.Mem.head _)
    apply Reach.step via _ (.head _)
    change LabelAudit.route q {} _ = _
    simp [LabelAudit.route,Node.symbol,Node.children,Scope.clear]

theorem Focus.actual (p : Focus c nt y path tail s) (sym : s.tree.symbol = some k) :
    ∃ u v ys, s.tree = .production k u v ys := by
  induction p with
  | leaf => cases sym; exact ⟨_,_,_,rfl⟩
  | next _ _ _ ih => exact ih sym

theorem Direct.to_leaf (d : Direct x path y atItem)
    (p : Focus c .StatementListItem y atItem false s)
    (kind : k ∈ immediate) (sym : s.tree.symbol = some k) (q : Labels.Check) :
    Reach q {} (tree ts us ρ σ x) {} s.tree := by
  have start : Reach q {} (tree ts us ρ σ x) {} x :=
    .step (.step .root rfl (.head _)) rfl (.head _)
  have seen := d.reach start
  obtain ⟨_,_,_,eq⟩ := p.actual sym
  rw [eq]
  exact (p.immediatePath kind eq).reach seen

theorem no_jumps (ok : Accepted .script (sourceFeatures r opts) src (tree ts us ρ σ x))
    (d : Direct x path y atItem) (p : Focus (base r) .StatementListItem y atItem false s)
    (sym : s.tree.symbol = some k) :
    k ≠ .ContinueStatement ∧ k ≠ .BreakStatement := by
  have clean := (clean_iff _ _).mp (labels_checked ok)
  constructor
  · rintro rfl
    have inside := clean.continueNested (d.to_leaf p (by decide) sym _) sym
    contradiction
  · rintro rfl
    have seen := d.to_leaf (ts := ts) (us := us) (ρ := ρ) (σ := σ) p (by decide) sym .nesting
    cases label : s.tree.children.find? (·.symbol == some .LabelIdentifier) with
    | none =>
      rcases clean.breakNested seen sym label with impossible|impossible <;> contradiction
    | some idNode =>
      obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some label)
      obtain ⟨_,found⟩ := reach_occurrence seen
      have correct := List.find?_some label
      have tag : idNode.symbol = some .LabelIdentifier := by simpa using correct
      obtain ⟨_,value⟩ := label_name ok (occurrence_child found pos) tag
      exact (List.not_mem_nil (a := _)) (clean.breakTarget (d.to_leaf p (by decide) sym _) sym label value)

end Ecma262.Runtime.StatementAudit
