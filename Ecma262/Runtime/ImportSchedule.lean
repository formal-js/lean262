module

public import Ecma262.Runtime.ImportSchedule.Mixed

@[expose] public section

namespace Ecma262.Runtime.ImportSchedule.Mixed
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- Both orders of the two rejections are distinguished because their
HostPromiseRejectionTracker events have different orders. -/
inductive Phase
  | issued | appended | dynamicFirst | joined | graphFirst | graphLast | dynamicLast

variable (r : Realm) (a b : Node)

def heap : Phase → Heap
  | .issued => issued r a b
  | .appended => appendChild r a (issued r a b)
  | .dynamicFirst => failDynamic r (issued r a b)
  | .joined => failDynamic r (appendChild r a (issued r a b))
  | .graphFirst => failGraph r b (appendChild r a (issued r a b))
  | .graphLast => failGraph r b (failDynamic r (appendChild r a (issued r a b)))
  | .dynamicLast => failDynamic r (failGraph r b (appendChild r a (issued r a b)))

def host : Machine (ecmaDispatch r) Phase where
  heap := heap r a b
  resolve := resolve
  graph n s g found := by
    cases s <;> try contradiction
    · change some first = some g at found; cases found
      exact ⟨.appended,⟨List.nil_prefix,List.prefix_rfl⟩,r,
        loadChild r a b (issued r a b) rfl rfl rfl rfl⟩
    · change some second = some g at found; cases found
      exact ⟨.graphFirst,⟨List.prefix_rfl,List.prefix_rfl⟩,r,
        failChild r b (heap r a b .appended) rfl rfl rfl rfl rfl rfl⟩
    · change some first = some g at found; cases found
      exact ⟨.joined,⟨List.nil_prefix,List.prefix_rfl⟩,r,
        loadChild r a b (heap r a b .dynamicFirst) rfl rfl rfl rfl⟩
    · change some second = some g at found; cases found
      exact ⟨.graphLast,⟨List.prefix_rfl,List.prefix_rfl⟩,r,
        failChild r b (heap r a b .joined) rfl rfl rfl rfl rfl rfl⟩
  dynamic n s d found := by
    cases s <;> try contradiction
    all_goals change some (dynamic r) = some d at found; cases found
    · exact ⟨.dynamicFirst,⟨List.prefix_rfl,List.prefix_rfl⟩,r,
        failExtra r (issued r a b) rfl rfl rfl rfl rfl⟩
    · exact ⟨.joined,⟨List.prefix_rfl,List.prefix_rfl⟩,r,
        failExtra r (heap r a b .appended) rfl rfl rfl rfl rfl⟩
    · exact ⟨.dynamicLast,⟨List.prefix_rfl,List.prefix_rfl⟩,r,
        failExtra r (heap r a b .graphFirst) rfl rfl rfl rfl rfl⟩

def trace := (host r a b).trace .issued

theorem contract : Contract (ecmaDispatch r) (trace r a b) (selected (trace r a b)) :=
  (host r a b).contract .issued

theorem order :
    selected (trace r a b) 0 = some (.graph 0) ∧
    (trace r a b 1).loadRequests = [second] ∧
    selected (trace r a b) 1 = some (.dynamic 0) ∧
    (trace r a b 2).loadRequests = [second] ∧
    selected (trace r a b) 2 = some (.graph 0) ∧
    (trace r a b 3).rejectionEvents = [(dynamicCap.promise,false),(graphCap.promise,false)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem quiescent (n : Nat) : (host r a b).state .issued (3+n) = .graphLast := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,Machine.state,ih]
    unfold Machine.tick
    generalize graphTurn (3+n) = t
    cases t <;> rfl

end Ecma262.Runtime.ImportSchedule.Mixed
