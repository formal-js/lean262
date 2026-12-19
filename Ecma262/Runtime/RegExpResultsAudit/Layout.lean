module

public import Ecma262.Runtime.RegExpResultsAudit.Output

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open Grammar RegExp

variable {tree : Node} {ns : List Name} {slots : Slots} {m : MatchResult}

private theorem list_size {xs : List Node}
    (ih : ∀ x ∈ xs, ∀ ys, resultCaptureNames x = some ys →
      ys.length = countLeftCapturingParensWithin x)
    (out : List (List Name)) (collected : (xs.map resultCaptureNames).mapM _root_.id = some out) :
    out.flatten.length = (xs.map countLeftCapturingParensWithin).sum := by
  induction xs generalizing out with
  | nil => cases collected; rfl
  | cons x xs rest =>
    simp only [List.map_cons,List.mapM_cons,id_eq,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at collected
    obtain ⟨head,here,tail,there,rfl⟩ := collected
    rw [List.flatten_cons,List.length_append,List.map_cons,List.sum_cons,ih x (.head _) _ here,
      rest (fun y e => ih y (.tail _ e)) _ there]

/-- Successful decoding always generates one position per capture,
including anonymous groups and repeated names. -/
theorem names_size {ns : List Name} (tree : Node) (names : resultCaptureNames tree = some ns) :
    ns.length = countLeftCapturingParensWithin tree := by
  have nested : ∀ x ∈ tree.children, ∀ ys, resultCaptureNames x = some ys →
      ys.length = countLeftCapturingParensWithin x := by
    intro x mem ys found
    exact names_size x found
  unfold resultCaptureNames at names
  rw [Ecma262.Grammar.Node.fold_eq] at names
  obtain ⟨children,eq,rest⟩ := Option.bind_eq_some_iff.mp names
  have size := list_size nested children eq
  unfold countLeftCapturingParensWithin
  rw [Ecma262.Grammar.Node.fold_eq]
  change ns.length = (isCapturingGroup tree).toNat + (tree.children.map countLeftCapturingParensWithin).sum
  rw [← size]
  cases tag : isCapturingGroup tree with
  | false =>
    simp only [tag,Bool.false_eq_true,ite_false,Option.pure_def,Option.some.injEq] at rest
    cases rest; simp
  | true =>
    simp only [tag,ite_true] at rest
    split at rest
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq; simp [Nat.add_comm]
    · cases rest; simp [Nat.add_comm]
termination_by sizeOf tree
decreasing_by
  have lt := List.sizeOf_lt_of_mem mem
  cases tree <;> simp [Node.children] at mem lt ⊢ <;> omega

theorem capture_limit (valid : validPattern annex tree) :
    countLeftCapturingParensWithin tree < 2^32-1 := by
  unfold validPattern at valid
  split at valid
  · dsimp only at valid
    split at valid
    · rename_i test
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp test).1
    · contradiction
  · contradiction

/-- Recover the actual capture count and all UTF-16 bounds directly
from the matcher, without assuming finite offsets or array sizes. -/
theorem Layout.of_hit (atPosition : RegExp.matchAt slots s j = some (some m))
    (valid : validPattern slots.annexB slots.pattern)
    (names : resultCaptureNames slots.pattern = some ns)
    (named : ∀ x, some x ∈ ns → slots.pattern.contains .GroupName = true)
    (unique : (participating m.captures ns).Nodup) : Layout s slots.pattern m ns := by
  obtain ⟨hit⟩ := PatternAudit.hit atPosition
  refine ⟨hit.count_eq.symm,hit.count_eq.symm ▸ capture_limit valid,names,
    (names_size _ names).trans hit.count_eq.symm,?_,named,unique⟩
  intro cap mem a eq
  rw [hit.captures] at mem
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp mem
  cases o with
  | none => contradiction
  | some part =>
    cases eq
    exact of_decide_eq_true (PatternAudit.capture_bounds (m := modeOf slots.flags) (s := s) part)

end Ecma262.Runtime.RegExpResultsAudit
