module

public import Ecma262.Grammar.Summary.Differences
public import Ecma262.Grammar.Summary.Refinement
public import Ecma262.Grammar.Summary.Runtime
public import Ecma262.Grammar.Summary.Surrogates

@[expose] public section

namespace Ecma262.Grammar.Summary

/-- Annex A is a reference index. Any of its section entries resolves
to precisely the non-Annex-B production list. It supports exactly the
same forests, even at goals whose productions use lexical tokens or
alternate syntactic parameters. Annex B overrides are described by
`overlay`; `same` characterizes when the lists coincide. -/
theorem correspondence (p : Part) (i : Nat) {n : NT} (ref : (entries p)[i]? = some n)
    (c : Config) (off : c.annexB = false) :
    (p,i) ∈ (resolve n).locations ∧ productions c n = rows n ∧
    ∀ args ts xs,
      (∃ d : Parse c n args ts, d.forest = xs) ↔ (∃ d : Goal c n args ts, d.forest = xs) := by
  have member := List.mem_of_getElem? ref
  exact ⟨location.mpr ref,plain off (listed_iff.mpr ⟨p,member⟩),fun _ _ => goal_forests member off⟩

end Ecma262.Grammar.Summary
