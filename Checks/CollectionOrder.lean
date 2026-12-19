import Ecma262.CollectionOrder

namespace Checks.CollectionOrder
open Ecma262 Ecma262.Collections Ecma262.CollectionKeys Ecma262.CollectionOrder

private def a := Value.null
private def b := Value.boolean false
private def c := Value.boolean true
private def neg := Value.number .negZero
private def pos := Value.number .zero
private def xs : SetData := [none,some (a,()),some (b,()),some (c,())]
private def moved := setAdd (delete a xs).2 a

/-- Equal cardinality (three live slots, four total) selects the Has walk.
A smaller size selects the key iterator, with its own order. -/
theorem size_branch :
    start (ι := Unit) .intersection xs (.finite 3) =
      .inl (.walk .intersection (.active 0) []) ∧
    start (ι := Unit) .intersection xs (.finite 2) =
      .inr (.getIterator fun it _ => .iterate it .intersection []) ∧
    (positive [⟨xs,a,true⟩,⟨xs,b,false⟩,⟨xs,c,true⟩]).eraseDups = [a,c] ∧
    (accepted [(c,xs),(a,xs),(c,xs)]).eraseDups = [c,a] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The call on a removes and re-adds it. It is revisited at index four.
If rejected on the first visit it can still be accepted on the second. -/
theorem live_cursor :
    next xs (.active 0) = (some (a,()),.active 2) ∧
    next moved (.active 2) = (some (b,()),.active 3) ∧
    next moved (.active 3) = (some (c,()),.active 4) ∧
    next moved (.active 4) = (some (a,()),.active 5) ∧
    next moved (.active 5) = (none,.finished) ∧
    (positive [⟨xs,a,false⟩,⟨moved,b,true⟩,⟨moved,c,true⟩,⟨moved,a,true⟩]).eraseDups = [b,c,a] ∧
    (positive [⟨xs,a,true⟩,⟨moved,b,true⟩,⟨moved,c,true⟩,⟨moved,a,true⟩]).eraseDups = [a,b,c] := by
  decide +kernel

/-- Difference's walk uses the private result list, not the mutated receiver. -/
theorem private_copy :
    advance (ι := Unit) moved (.walk .difference (.active 0) xs) =
      .has a (fun yes => .walk .difference (.active 2) (removeIf xs a yes)) ∧
    advance (ι := Unit) moved (.walk .intersection (.active 0) []) =
      .has b (fun yes => .walk .intersection (.active 3) (if yes then setAdd [] b else [])) := by
  exact ⟨rfl,rfl⟩

theorem canonical_keys :
    extend (keys xs) [pos,b,pos,a,.undefined] = [a,b,c,pos,.undefined] ∧
    (accepted [(neg,[]),(a,xs),(neg,setAdd xs pos),(pos,setAdd xs neg)]).eraseDups =
      [a,pos] ∧
    symmetric [a,b,c] [(a,xs),(neg,xs),(a,moved),(pos,setAdd moved pos),(a,[])] =
      [b,c,a] := by
  decide +kernel

/-- Equal canonical keys can have different receiver membership at
successive yields; in that case symmetric difference can move the key. -/
theorem reentrant_yields :
    Yields () .symmetricDifference xs [(a,xs),(a,[])] moved ∧
    symmetric (keys xs) [(a,xs),(a,[])] = [b,c,a] := by
  refine ⟨?_,rfl⟩
  exact .more (ys := (delete a xs).2) rfl (.more (ys := moved) rfl .nil)

/-- The disjointness branch changes direction on the same threshold as
intersection. The subset and superset size failures do not start iteration. -/
theorem predicates :
    start (ι := Unit) .disjoint xs (.finite 3) =
      .inl (.walk .disjoint (.active 0) []) ∧
    start (ι := Unit) .disjoint xs (.finite 2) =
      .inr (.getIterator fun it _ => .iterate it .disjoint []) ∧
    start (ι := Unit) .subset xs (.finite 2) = .inl (.flag false) ∧
    start (ι := Unit) .superset xs .infinity = .inl (.flag false) ∧
    afterKey () .disjoint [] (setAdd xs pos) (some neg) = .closeFalse () ∧
    afterKey () .superset [] (setAdd xs pos) (some neg) = .iterate () .superset [] ∧
    afterKey () .superset [] xs (some neg) = .closeFalse () ∧
    afterKey () .superset [] xs none = .flag true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Checks.CollectionOrder
