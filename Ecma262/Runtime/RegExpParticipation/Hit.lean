module

public import Ecma262.Runtime.RegExpParticipation.Names
public import Ecma262.Runtime.RegExpParticipation.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

open RegExpResultsAudit (Name Capture participating Layout)
open RegExpResults (resultCaptureNames)
variable {slots : Slots} {s : JSString} {result : MatchResult} {ns : List Name}
    {cs : List Capture} {a u v : Bool} {source : Source}

private theorem active_map {matchState : MatchState n}
    (active : Active (convertMatch s u matchState).captures i) :
    Active matchState.captures i := by
  obtain ⟨_,idx⟩ := active
  simp only [convertMatch,List.getElem?_map] at idx
  obtain ⟨o,found,v⟩ := Option.map_eq_some_iff.mp idx
  cases o
  · contradiction
  · exact ⟨_,found⟩

theorem exclusive (shape : Shaped slots.pattern)
    (hit : RegExp.matchAt slots s k = some (some result))
    (apart : Apart slots.pattern 0 i j) (left : Active result.captures i)
    (right : Active result.captures j) : False := by
  unfold RegExp.matchAt at hit
  dsimp only at hit
  cases e : RegExp.compile slots.pattern slots.annexB slots.record with
  | none => rw [e] at hit;contradiction
  | some f =>
    rw [e] at hit
    simp only [Option.bind_eq_bind,Option.bind_some] at hit
    split at hit
    · unfold finishMatch at hit
      split at hit
      · cases hit
      · cases hit
      · rename_i state matched
        cases hit
        exact compiled shape e matched apart (active_map left) (active_map right)
    · contradiction

theorem unique (shape : Shaped slots.pattern) (valid : validGroupNames slots.pattern)
    (names : Names slots.pattern ns) (hit : RegExp.matchAt slots s k = some (some result))
    (first : ns[i]? = some (some name)) (second : ns[j]? = some (some name))
    (left : Active result.captures i) (right : Active result.captures j) : i = j := by
  obtain ⟨p,x⟩ := names first 0
  obtain ⟨q,y⟩ := names second 0
  rw [Nat.zero_add] at x y
  by_cases same : i = j
  · exact same
  · rcases distinct valid x y same with sep|sep
    · exact (exclusive shape hit sep left right).elim
    · exact (exclusive shape hit sep right left).elim

theorem member (mem : name ∈ participating cs ns) :
    ∃ j, ns[j]? = some (some name) ∧ Active cs j := by
  induction cs generalizing ns with
  | nil => contradiction
  | cons c cs ih =>
    cases ns with
    | nil => contradiction
    | cons nm ns =>
      rw [participating,List.mem_append] at mem
      rcases mem with now|later
      · cases c <;> cases nm <;> simp [RegExpResultsAudit.step] at now
        subst name
        exact ⟨0,rfl,_,rfl⟩
      · obtain ⟨i,label,active⟩ := ih later
        exact ⟨i+1,label,active⟩

theorem distinct_names (once : ∀ i j name, ns[i]? = some (some name) →
    ns[j]? = some (some name) → Active cs i → Active cs j → i = j) :
    (participating cs ns).Nodup := by
  induction cs generalizing ns with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    cases ns with
    | nil => exact List.nodup_nil
    | cons nm ns =>
      have tail := ih (ns := ns) (fun i j nm first second a z =>
        Nat.succ.inj (once (i+1) (j+1) nm first second a z))
      rw [participating]
      cases c <;> cases nm <;> try exact tail
      refine List.nodup_cons.mpr ⟨?_,tail⟩
      intro mem
      obtain ⟨j,found,active⟩ := member mem
      exact Nat.zero_ne_add_one _ (once 0 (j+1) _ rfl found ⟨_,rfl⟩ active)

private theorem accepted (ok : PatternGrammar.accepted a u v named source tree) :
    Shaped tree ∧ validPattern a tree = true := by
  obtain ⟨_,d,_,rfl,_,valid⟩ := ok
  exact ⟨parsed d,valid⟩

theorem parsed_shape (ok : ParsePattern a source u v (some tree)) :
    Shaped tree ∧ validPattern a tree = true := by
  rw [ParsePattern,PatternGrammar.success] at ok
  split at ok
  · contradiction
  split at ok
  · rename_i both
    obtain ⟨e,_⟩ := (Bool.and_eq_true _ _).mp both
    subst a
    obtain ⟨first,old,answer⟩ := ok
    split at answer
    · exact accepted answer
    · subst tree;exact accepted old
  · exact accepted ok

/-- A real ParsePattern success and an actual matcher hit suffice.
In particular no callback promises valid named captures, and there is
no separate assumption of uniqueness on the output. -/
theorem layout (ok : ParsePattern slots.annexB source u v (some slots.pattern))
    (hit : RegExp.matchAt slots s k = some (some result)) :
    ∃ ns, Layout s slots.pattern result ns := by
  obtain ⟨shape,valid⟩ := parsed_shape ok
  have groups := valid_groups valid
  obtain ⟨ns,found,names⟩ := decode (valid_named groups)
  exact ⟨ns,Layout.of_hit hit valid found (fun _ member => Names.named names shape member)
    (distinct_names (fun _ _ _ => unique shape groups names hit))⟩

end Ecma262.Runtime.RegExpParticipation
