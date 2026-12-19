module

public import Ecma262.Runtime.ProxyReentry.Properties

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}



/-- Soundness of all post-call checks. These cases share no assumptions
about callable types, frames, mutation footprints or intermediate heaps. -/
theorem validation (c : Coherent s)
    (ok : eval (bounded s act) (validate a v m) h f (.ok x)) : Fits s m x := by
  cases m with
  | getProto | call | construct =>
    exact ⟨rfl,fun _ _ _ => rfl⟩
  | setProto =>
    simp only [validate] at ok
    split at ok
    · obtain ⟨_,⟨⟩,stable,done⟩ := read ok
      cases finish done
      exact ⟨stable_ok c stable,fun _ _ _ => rfl⟩
    cases finish ok
    exact ⟨rfl,fun _ _ _ => rfl⟩
  | extensible =>
    obtain ⟨_,_,ext,check⟩ := read ok
    cases (checked check).2
    exact (ask ext).1
  | prevent =>
    exact ⟨rfl,fun _ _ _ => rfl⟩
  | own j =>
    cases v <;> first | exact (impossible ok).elim | skip
    case undefined =>
      obtain ⟨_,⟨⟩,gone,done⟩ := read ok
      cases finish done
      refine ⟨by simp [Invariants.History.normalOK],?_⟩
      intro k p mem
      have ne : j ≠ k := by rintro rfl; exact conceal_ok c gone p mem
      simp [respectsProperty,ne]
    case object =>
      obtain ⟨_,_,desc,more⟩ := read ok
      obtain ⟨_,_,size,more⟩ := read more
      obtain ⟨_,_,_,test⟩ := read more
      obtain ⟨allowed,rfl⟩ := checked test
      exact own_ok c (ask desc).1 (ask size).1 allowed
  | defineOwn j d =>
    simp only [validate] at ok
    split at ok
    · obtain ⟨_,_,desc,more⟩ := read ok
      obtain ⟨_,_,size,test⟩ := read more
      obtain ⟨allowed,rfl⟩ := checked test
      exact define_ok c (ask desc).1 (ask size).1 allowed
    cases finish ok
    constructor <;> simp [Invariants.History.normalOK,respectsProperty]
  | get =>
    obtain ⟨_,_,desc,test⟩ := read ok
    obtain ⟨allowed,rfl⟩ := checked test
    exact get_ok c (ask desc).1 allowed
  | set =>
    simp only [validate] at ok
    split at ok
    · obtain ⟨_,_,desc,test⟩ := read ok
      obtain ⟨allowed,rfl⟩ := checked test
      exact set_ok c (ask desc).1 allowed
    cases finish ok
    constructor <;> simp [Invariants.History.normalOK,respectsProperty]
  | has j | delete j =>
    simp only [validate] at ok
    split at ok
    all_goals
      first
      | cases finish ok; constructor <;> simp [Invariants.History.normalOK,respectsProperty]
      | obtain ⟨_,⟨⟩,gone,done⟩ := read ok
        cases finish done
        refine ⟨rfl,?_⟩
        intro k p mem
        have ne : j ≠ k := by rintro rfl; exact conceal_ok c gone p mem
        simp [respectsProperty,ne]
  | ownKeys =>
    obtain ⟨_,_,_,more⟩ := read ok
    split at more
    · exact keys_ok c (by assumption) more
    exact (impossible more).elim
  | protoCycle | isArray => exact (impossible ok).elim

theorem normal_fits {r : Realm} {name : Key} (c : Coherent s)
    (ok : eval (bounded s act) (order r t u name m) h f (.ok x)) : Fits s m x := by
  obtain ⟨_,_|fn,_,more⟩ := read ok
  · exact ask more
  obtain ⟨_,_,_,stage⟩ := read more
  obtain ⟨_,_,_,result⟩ := read stage
  exact validation c result

end Ecma262.Runtime.ProxyReentry
