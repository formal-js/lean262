module

public import Ecma262.RegExp.Reader.Escape.Mixed.Inverse

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar PatternGrammar Forests
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {slots : Slots} {src flags : JSString} {annex : Bool}

theorem represented (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (parsed : Escape.parses slots slots.source slots.pattern) :
    Represents h.context slots.pattern (sequence (points slots.source slots.flags)) := by
  change success _ _ _ _ _ at parsed
  rw [success,ite_eq_right h.distinct,ite_eq_right (by simpa using h.main)] at parsed
  obtain ⟨count,d,_,e,_⟩ := parsed
  rw [←e]
  exact Inverse.result h.context h.main d (simple_points ok _)

theorem initialized (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (parsed : Escape.parses slots slots.source slots.pattern) : Ready slots := by
  have rep := represented h ok parsed
  exact ⟨h.valid,parsed,compiled rep _ (fits slots.source slots.flags),[],rep.no_names⟩

theorem reader (h : Flags annex flags) (ok : Admits src.val) (budget : Nat) :
    ∃ tree, (totalParsePattern annex src flags budget).val = some tree ∧ Ready ⟨src,flags,tree,annex⟩ := by
  obtain ⟨tree,pass,_⟩ := plain_parses h ok
  match totalParsePattern annex src flags budget with
  | ⟨none,no⟩ => exact False.elim (no ⟨tree,pass⟩)
  | ⟨some t,p⟩ => exact ⟨t,rfl,initialized h ok p⟩

theorem cover (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (displayPattern slots budget).isSome = true ↔ Escape.parses slots slots.source slots.pattern := by
  refine ⟨fun result => ((displayPattern_iff ..).mp result).1.parsed,fun parsed => ?_⟩
  have valid := initialized h ok parsed
  by_cases empty : slots.source.val = []
  · exact (displayPattern_empty _ budget (Subtype.ext empty)).mpr valid
  · exact (displayPattern_iff ..).mpr ⟨valid,escaped slots.source size,suggested ok empty size,
      display_capable h ok empty size (represented h ok parsed)⟩

theorem actual (h : Flags annex flags) (ok : Admits src.val)
    (size : (src.val.flatMap emit).length < 2^53) (readBudget displayBudget : Nat) :
    ∃ tree, (totalParsePattern annex src flags readBudget).val = some tree ∧
      (displayPattern ⟨src,flags,tree,annex⟩ displayBudget).isSome = true := by
  obtain ⟨tree,eq,valid⟩ := reader h ok readBudget
  exact ⟨tree,eq,(cover h ok size _).mpr valid.parsed⟩

theorem certified (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (parsed : Escape.parses slots slots.source slots.pattern) (ne : slots.source.val ≠ []) (size) :
    EscapePattern slots (escaped slots.source size) :=
  (display_capable h ok ne size (represented h ok parsed)).sound (initialized h ok parsed)

theorem position {s : JSString} (ok : Admits s.val) (ne : s.val ≠ []) (size) :
    ∃ tail, candidates s none = s :: escaped s size :: tail := by
  have non : s.val.isEmpty = false := by simp [ne]
  rw [candidates,pointwise,non,propose_eq ok]
  simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_cons]
  rw [fromUnits,dite_eq_left size]
  exact ⟨_,rfl⟩

theorem pick_second (valid : Ready slots) {s : JSString} {tail : List JSString}
    (order : candidates slots.source none = slots.source :: s :: tail)
    (blocked : ¬ Escape.literal slots.source slots.flags)
    (yes : CanDisplay slots s) (budget : Nat) :
    (displayPattern slots budget).map Subtype.val = some s := by
  have no : ¬ CanDisplay slots slots.source := fun h => blocked h.1
  have head : ∃ proof, resolve (choose (CanDisplay slots)
      (fun s => .ok (canDisplay slots s budget valid)) (candidates slots.source none)) = .found s proof := by
    rw [order]
    rw [choose]
    simp only [show canDisplay slots slots.source budget valid = .isFalse no from Subsingleton.elim ..]
    rw [choose]
    simp only [show canDisplay slots s budget valid = .isTrue yes from Subsingleton.elim ..]
    exact ⟨⟨.tail _ (.head _),yes⟩,rfl⟩
  have found : ∃ proof, chooseDisplay slots budget none = .found s proof := by
    unfold chooseDisplay
    rw [show ready slots budget = .isTrue valid from Subsingleton.elim ..]
    simp only
    obtain ⟨w,eq⟩ := head
    rw [eq]
    exact ⟨⟨w.1,valid,yes⟩,rfl⟩
  obtain ⟨proof,eq⟩ := found
  rw [displayPattern,eq]
  rfl

theorem pick_first (valid : Ready slots) (printable : Escape.literal slots.source slots.flags)
    (budget : Nat) : (displayPattern slots budget).map Subtype.val = some slots.source := by
  have yes := CanDisplay.identity valid printable
  have head : ∃ proof, resolve (choose (CanDisplay slots)
      (fun s => .ok (canDisplay slots s budget valid)) (candidates slots.source none)) =
        .found slots.source proof := by
    rw [candidates,pointwise,List.cons_append,choose]
    simp only [show canDisplay slots slots.source budget valid = .isTrue yes from Subsingleton.elim ..]
    exact ⟨⟨.head _,yes⟩,rfl⟩
  have found : ∃ proof, chooseDisplay slots budget none = .found slots.source proof := by
    unfold chooseDisplay
    rw [show ready slots budget = .isTrue valid from Subsingleton.elim ..]
    simp only
    obtain ⟨w,eq⟩ := head
    rw [eq]
    exact ⟨⟨w.1,valid,yes⟩,rfl⟩
  obtain ⟨proof,eq⟩ := found
  rw [displayPattern,eq]
  rfl

/-- On every nonempty input in the fragment, the actual choice is the
original source when printable, and the pointwise escaped spelling otherwise.
No assumption of unambiguous parsing or of a particular successful derivation. -/
theorem selected (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (parsed : Escape.parses slots slots.source slots.pattern) (ne : slots.source.val ≠ [])
    (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat) :
    (displayPattern slots budget).map Subtype.val =
      some (if @decide _ (literal slots.source slots.flags budget) then slots.source
        else escaped slots.source size) := by
  have valid := initialized h ok parsed
  cases literal slots.source slots.flags budget with
  | isTrue yes => exact pick_first valid yes budget
  | isFalse no =>
    obtain ⟨_,eq⟩ := position ok ne size
    exact pick_second valid eq no (display_capable h ok ne size (represented h ok parsed)) budget

/-- Source and flags determine a single spelling even when another parse
tree was selected to construct a second RegExp object. A previously chosen
spelling remains accepted for the second object. -/
theorem replay {other : Slots} (h : Flags slots.annexB slots.flags) (ok : Admits slots.source.val)
    (parsed : Escape.parses slots slots.source slots.pattern) (ne : slots.source.val ≠ [])
    (size : (slots.source.val.flatMap emit).length < 2^53) (budget : Nat)
    (h' : Flags other.annexB other.flags) (parsed' : Escape.parses other other.source other.pattern)
    (a : slots.source = other.source) (b : slots.flags = other.flags) (next : Nat) :
    (displayPattern slots budget).map Subtype.val = (displayPattern other next).map Subtype.val ∧
    ∀ s, (displayPattern slots budget).map Subtype.val = some s →
      (displayPattern other next (some s)).map Subtype.val = some s := by
  have ok' : Admits other.source.val := a ▸ ok
  have ne' : other.source.val ≠ [] := a ▸ ne
  have size' : (other.source.val.flatMap emit).length < 2^53 := a ▸ size
  have eq : (displayPattern slots budget).map Subtype.val = (displayPattern other next).map Subtype.val := by
    rw [displayPattern_budget slots budget next, selected h ok parsed ne size,selected h' ok' parsed' ne' size']
    let check := fun src flags => @decide _ (literal src flags next)
    have same : check slots.source slots.flags = check other.source other.flags := by rw [a,b]
    unfold check at same
    rw [same]
    simp only [escaped,a]
  refine ⟨eq,?_⟩
  rw [eq]
  intro s found
  have yes : CanDisplay other s := by
    unfold displayPattern at found
    split at found
    · rename_i out proof _
      cases Option.some.inj found
      exact proof.2.2
    · contradiction
  have pass := (displayPattern_iff other next (some s)).mpr
    ⟨initialized h' ok' parsed',s,.head _,yes⟩
  obtain ⟨out,ans⟩ := Option.isSome_iff_exists.mp pass
  have outEq := displayPattern_stable other next s (s := out.val) (by rw [ans];rfl)
  rw [ans];exact congrArg some outEq

end Ecma262.RegExp.Reader.Respell.Mixed
