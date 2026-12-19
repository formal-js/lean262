module

public import Ecma262.RegExp.PatternSyntaxAudit.Modes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.PatternSyntaxAudit
open Grammar PatternGrammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {a b u v : Bool} {node tree : Node} {env : Env} {ts : Grammar.Stream}
    {xs : List Node} {count : Nat}

def passes (check : Node → Bool) :=
  Node.fold (fun n below => check n && below.all id)

private theorem children (step : Node → List Bool → Bool) (ns : List Node) :
    Node.foldChildren step ns = ns.map (Node.fold step) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [Node.foldChildren,List.map_cons,ih]

private theorem equation (check : Node → Bool) (x : Node) :
    passes check x = (check x && x.children.all (passes check)) := by
  cases x <;> simp [passes,Node.fold,Node.children,children,List.all_map,Function.comp_def]

theorem passes_iff (check : Node → Bool) (x : Node) :
    passes check x = true ↔ Every (fun y => check y = true) x := by
  rw [equation,Bool.and_eq_true_iff,List.all_eq_true]
  have ih (y : Node) (m : y ∈ x.children) := passes_iff check y
  constructor
  · rintro ⟨here,below⟩
    exact .cons here (fun y m => (ih y m).mp (below y m))
  · intro h
    exact ⟨h _ .here,fun y m => (ih y m).mpr (h.child m)⟩
termination_by sizeOf x
decreasing_by
  have lt := List.sizeOf_lt_of_mem m
  cases x <;> simp [Node.children] at lt ⊢ <;> omega

/-- The global capture and name checks are followed by all local early
errors at every occurrence, including the alternatives not visited at run time. -/
theorem valid_iff (web : Bool) :
    let root := Node.production .Pattern ts env xs
    validPattern web root = true ↔
      countLeftCapturingParensWithin root < 2^32 - 1 ∧ validGroupNames root = true ∧
      Every (fun y => validPatternNode web (env .UnicodeSetsMode) root
        (countLeftCapturingParensWithin root) y = true) root := by
  intro x
  rw [← passes_iff]
  simp [x,validPattern,passes]
  split
  · rename_i g
    simp [g.1,g.2]
  · rename_i g
    simp [← and_assoc,g]

theorem root_shape (d : Parse (config a u named count) .Pattern (arguments u v named) ts) :
    ∃ ys, root d = .production .Pattern ts
      (bindArgs (config a u named count) (fun _ => false) (arguments u v named)) ys := by
  cases d with
  | call _ _ _ _ t => cases t; exact ⟨_,rfl⟩

theorem accepted_checks (h : accepted a u v named source tree) :
    validGroupNames tree = true ∧
    Every (fun y => validPatternNode a v tree (countLeftCapturingParensWithin tree) y = true) tree := by
  obtain ⟨_,d,_,rfl,_,ok⟩ := h
  obtain ⟨_,eq⟩ := root_shape d
  rw [eq] at ok ⊢
  have yes := (valid_iff _).mp ok
  cases u <;> cases v <;> cases named <;> exact yes.2

theorem class_range (h : Aligned a u v (.production .NonemptyClassRanges ts env xs)) :
    v = false ∧ env .UnicodeMode = u ∧ env .Sep = false := by
  simpa [Aligned,permitted,and_assoc] using h

theorem class_range_no_dash (h : Aligned a u v (.production .NonemptyClassRangesNoDash ts env xs)) :
    v = false ∧ env .UnicodeMode = u ∧ env .Sep = false := by
  simpa [Aligned,permitted,and_assoc] using h

/-- No Unicode spelling reaches the BMP range exception added by Annex B. -/
theorem test_eq (b : Bool) (aligned : Aligned a true v node) :
    validPatternNode a v tree count node = validPatternNode b v tree count node := by
  unfold validPatternNode
  split <;> try rfl
  · rw [(class_range aligned).2.1]
    simp [validClassRange]
  · rw [(class_range_no_dash aligned).2.1]
    simp [validClassRange]

theorem range_endpoints (h : accepted a u v named source tree)
    (atRange : Below tree (.production .NonemptyClassRanges ts env [l,mid,r,next]))
    (ok : v → u) :
    v = false ∧ (if isCharacterClass l || isCharacterClass r then a = true ∧ u = false
      else orderedEndpoints l r = true) := by
  have good := (accepted_checks h).2 _ atRange
  obtain ⟨_,d,_,rfl,_⟩ := h
  obtain ⟨off,same,_⟩ := class_range (modes ok d _ atRange)
  refine ⟨off,?_⟩
  change validClassRange a (env .UnicodeMode) l r = true at good
  simpa [validClassRange,same] using good

theorem accepted_modes (h : accepted a u v named source tree) (ok : v → u) :
    Every (Aligned a u v) tree := by
  obtain ⟨_,d,_,rfl,_⟩ := h
  exact modes ok d

theorem range_no_dash_endpoints (h : accepted a u v named source tree)
    (atRange : Below tree (.production .NonemptyClassRangesNoDash ts env [l,mid,r,next]))
    (ok : v → u) :
    v = false ∧ (if isCharacterClass l || isCharacterClass r then a = true ∧ u = false
      else orderedEndpoints l r = true) := by
  have good := (accepted_checks h).2 _ atRange
  obtain ⟨off,same,_⟩ := class_range_no_dash (accepted_modes h ok _ atRange)
  refine ⟨off,?_⟩
  change validClassRange a (env .UnicodeMode) l r = true at good
  simpa [validClassRange,same] using good

theorem decimal_bound (h : accepted a u v named source tree)
    (atEscape : Below tree (.production .AtomEscape ts env [.production .DecimalEscape span params xs])) :
    capturingGroupNumber (.production .DecimalEscape span params xs) ≤ countLeftCapturingParensWithin tree :=
  of_decide_eq_true ((accepted_checks h).2 _ atEscape)

theorem quantifier_order (h : accepted a u v named source tree)
    (site : Below tree (.production .QuantifierPrefix ts env [l,lo,sep,hi,r])) :
    numeralValue 10 lo.text ≤ numeralValue 10 hi.text :=
  of_decide_eq_true ((accepted_checks h).2 _ site)

theorem invalid_braces (h : accepted a u v named source tree) :
    ¬ Below tree (.production .ExtendedAtom ts env [.production .InvalidBracedQuantifier span params xs]) := by
  intro bad
  exact Bool.noConfusion ((accepted_checks h).2 _ bad)

end Ecma262.RegExp.PatternSyntaxAudit
