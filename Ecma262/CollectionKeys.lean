module

public import Ecma262.CollectionKeys.Direct
public import Ecma262.CollectionKeys.Grouping
public import Ecma262.CollectionKeys.Observation
public import Ecma262.CollectionKeys.Slots

@[expose] public section

/-!
Key uniqueness, canonicalization and observable effects for Maps,
Sets, WeakMaps and WeakSets. The slot model is the draft's abstract
List, including deleted entries. These results concern semantics and
make no complexity claim about operating on those Lists.
-/
