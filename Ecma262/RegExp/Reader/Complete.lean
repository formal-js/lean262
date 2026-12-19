module

public import Ecma262.RegExp.Reader.ExactOrder
public import Ecma262.RegExp.Reader.Search

@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar PatternGrammar

namespace Forests

abbrev Pattern (annex unicode sets named : Bool) (source : Source) (count : Nat) :=
  Parse (config annex unicode named count) .Pattern
    (arguments unicode sets named) (input source)

/-- Share the same verified chart among forest enumeration and all
nested priority decisions. This additional budget changes only speed. -/
def cache (annex unicode sets named : Bool) (src : Source) (n fuel : Nat) :=
  let c := config annex unicode named n
  let args := arguments unicode sets named
  Chart.totalCache c ⟨.Pattern,bindArgs c (fun _ => false) args,input src⟩ (max 200000 fuel)

def patterns (annex unicode sets named : Bool) (src : Source) (count : Nat)
    (find : Chart.Lookup (config annex unicode named count) Empty) :
    Except Empty (All (Pattern annex unicode sets named src count)) :=
  enumerate find (fun _ => false) [.call .Pattern (arguments unicode sets named)]
    (input src) [] rfl (by change 1 ≤ 14; decide)

abbrev resolve {α : Type} := @Chart.unexceptional α

/-- Capture counts suggested by one arbitrary parse do not exclude
other counts. Compute a finite cover from the widest admissible grammar,
using the actual forest of *every* unrestricted parse. -/
def counts (annex unicode sets named : Bool) (src : Source) (fuel : Nat) :
    Except Empty {xs : List Nat // ∀ tree, accepted annex unicode sets named src tree →
      countLeftCapturingParensWithin tree ∈ xs} := do
  let chart := cache annex unicode sets named src maxCaptures fuel
  let find := chart.find
  let ds ← patterns annex unicode sets named src maxCaptures find
  return ⟨(ds.val.map (fun d => countLeftCapturingParensWithin (root d))).eraseDups,by
    intro tree ok
    obtain ⟨d,rfl⟩ := accepted_wide ok
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨d,ds.property _,rfl⟩)⟩

/-- The extra predicate supports the BMP second pass. When a named
parse triggers a failing second pass, a different first parse with no
GroupName would still be a valid witness. -/
def atCount (annex unicode sets named : Bool) (src : Source) (test : Node → Bool)
    (fuel count : Nat) :
    Except Empty (Choice (fun tree => (accepted annex unicode sets named src tree ∧
        test tree = true) ∧ countLeftCapturingParensWithin tree = count)) := do
  let chart := cache annex unicode sets named src count fuel
  let find := chart.find
  let ds ← patterns annex unicode sets named src count find
  let P := fun d : Pattern annex unicode sets named src count =>
    (countLeftCapturingParensWithin (root d) = count ∧
     validPattern annex (root d) = true ∧ test (root d) = true) ∧ recursivelyOrdered d
  let chosen ← chooseAll ds P fun d => do
    if ok : countLeftCapturingParensWithin (root d) = count ∧
        validPattern annex (root d) = true ∧ test (root d) = true then
      match ← exactOrder find d with
      | .isTrue priority => return .isTrue ⟨ok,priority⟩
      | .isFalse no => return .isFalse (fun yes => no yes.2)
    else return .isFalse (fun yes => ok yes.1)
  match chosen with
  | .found d h =>
    let pass : accepted annex unicode sets named src (root d) :=
      ⟨count,d,h.2,rfl,h.1.1.symm,h.1.2.1⟩
    return .found (root d) ⟨⟨pass,h.1.2.2⟩,h.1.1⟩
  | .absent no => return .absent (by
      rintro ⟨tree,⟨⟨n,d,priority,rfl,eq,ok⟩,yes⟩,counted⟩
      have same : n = count := eq.trans counted
      subst n
      exact no ⟨d,⟨counted,ok,yes⟩,priority⟩)

/-- A finite cover need only contain the keys of successful witnesses,
and need not show that the suggested keys themselves are attainable. -/
def byKey {α : Type} (P : α → Prop) (key : α → Nat)
    (test : (k : Nat) → Except Empty (Choice (fun x => P x ∧ key x = k)))
    (keys : List Nat) (cover : ∀ x, P x → key x ∈ keys) : Except Empty (Choice P) :=
  match keys with
  | [] => .ok (.absent (fun ⟨x,ok⟩ => by have := cover x ok; contradiction))
  | k :: ks => do
    match ← test k with
    | .found x ok => return .found x ok.1
    | .absent no =>
      byKey P key test ks (fun x ok =>
        (List.mem_cons.mp (cover _ ok)).resolve_left (fun eq => no ⟨x,ok,eq⟩))

def select (annex unicode sets named : Bool) (source : Source) (fuel : Nat)
    (test : Node → Bool) :
    Except Empty (Choice (fun tree => accepted annex unicode sets named source tree ∧
      test tree = true)) := do
  let ns ← counts annex unicode sets named source fuel
  byKey _ countLeftCapturingParensWithin (atCount annex unicode sets named source test fuel)
    ns.val (fun tree ok => ns.property tree ok.1)

def decidePass (annex unicode sets named : Bool) (source : Source) (fuel : Nat) :
    Except Empty (Answer (Pass annex unicode sets named source)) := do
  match ← select annex unicode sets named source fuel (fun _ => true) with
  | .found tree h => return ⟨some tree,h.1⟩
  | .absent no => return ⟨none,fun ⟨tree,ok⟩ => no ⟨tree,ok,rfl⟩⟩

/-- A mandatory second pass does not require uniqueness of the first
tree. All acceptable first trees must contain a name. An exhibited
unnamed first tree is instead sufficient for success. -/
def unnamedFirst (source : Source) (fuel : Nat) {first : Node}
    (ok : accepted true false false false source first)
    (named : first.contains .GroupName) :
    Except Empty (Choice (fun tree =>
      accepted true false false false source tree ∧ (!tree.contains .GroupName) = true)) := do
  match forcedFirst source fuel ok with
  | .ok fixed => return .absent (by
      rintro ⟨tree,valid,no⟩
      rw [fixed.down tree valid,named] at no
      contradiction)
  | .error _ => select true false false false source fuel (fun n => !n.contains .GroupName)

end Forests

/-- Retain the short witness and uniqueness routes for common cases.
If they find a priority conflict, a count mismatch or an ambiguous
early error, use exhaustive search. Exhaustion remains inconclusive. -/
def completePass (annex unicode sets named : Bool) (source : Source) (fuel : Nat) :
    Except Chart.CheckFailure (Answer (Pass annex unicode sets named source)) :=
  match readPass annex unicode sets named source fuel with
  | .ok answer => .ok answer
  | .error (.chart err) => .error err
  | .error _ => .ok (Forests.resolve (Forests.decidePass annex unicode sets named source fuel))

def totalPass (annex unicode sets named : Bool) (source : Source) (fuel : Nat) :
    Except Empty (Answer (Pass annex unicode sets named source)) :=
  match readPass annex unicode sets named source fuel with
  | .ok answer => .ok answer
  | .error _ => Forests.decidePass annex unicode sets named source fuel

end Ecma262.RegExp.Reader
