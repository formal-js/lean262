import Ecma262.Runtime.RegExpResultsAudit
import Checks.RegExpStatic

namespace Checks.RegExpResultsAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpResultsAudit
open RegExpExecAudit (Data)
open RegExp (MatchResult Slots)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn : ObjectId} {h : Heap} {c : Cell}
local notation "dispatch" => ecmaDispatch initial opts host policy

def slot : Slots := ⟨lit "(?<x>)|(?<\\u0078>)",lit "d",RegExpStatic.separate,false⟩
def x : Name := some (lit "x")
def names : List Name := [x,x]
def part : Capture := some ⟨0,0⟩
def answer : MatchResult := ⟨0,[part,none]⟩

theorem stopped : MatchAt JSString.empty slot 0 0 answer := by
  change RegExpExecAudit.first JSString.empty slot 0 = _
  rw [RegExpExecAudit.first,dite_eq_right (by decide)]
  rfl

theorem layout : Layout JSString.empty slot.pattern answer names :=
  Layout.of_hit (RegExpExecAudit.first_hit stopped).2.2.1
    RegExpStatic.duplicates_depend_on_disjunction.1 (by decide +kernel)
    (fun _ _ => by decide +kernel) (by decide +kernel)

theorem duplicate_projections :
    (rows [] answer.captures names).map Row.selected = [x,none] ∧
    (rows [] [none,part] names).map Row.selected = [x,x] ∧
    (rows [] [none,none] names).map Row.selected = [x,x] ∧
    captured JSString.empty part = .string JSString.empty ∧
    captured JSString.empty none = .undefined := by decide +kernel

theorem two_participants : ¬ Valid JSString.empty true [part,part] names :=
  fun valid => (by decide +kernel : ¬(participating [part,part] names).Nodup) valid.unique

theorem named_indices (entry : RegExpPublic.Link r h .exec fn)
    (read : Data h obj c (.number (.ofInt 0)) true) (slots : c.regExp = some slot)
    (space : Room h) :
    ∃ f a, Runs dispatch h (call (.object fn) (.object obj) [.string JSString.empty])
      f (.ok (.object a)) ∧ Published h 3 f a ∧ f.objects obj = some c ∧ Room f := by
  exact public_exists (i := 0) entry.code read (by decide) slots layout stopped
    ⟨Nat.le_refl 0,Nat.le_refl 0⟩ space

/-- In the first successful alternative the later, escaped spelling of
the same name does not overwrite the participating empty pair. -/
theorem observed_alias (entry : RegExpPublic.Link r h .exec fn)
    (read : Data h obj c (.number (.ofInt 0)) true) (slots : c.regExp = some slot)
    (space : Room h) :
    ∃ f a, Runs dispatch h (call (.object fn) (.object obj) [.string JSString.empty])
      f (.ok (.object a)) ∧ NamedPair r f a 0 (lit "x") ⟨0,0⟩ := by
  obtain ⟨_,_,go,_⟩ := named_indices (initial := initial) (opts := opts) (host := host)
    (policy := policy) entry read slots space
  exact ⟨_,_,go,public_alias (i := 0) entry.code read (by decide) slots layout stopped rfl rfl rfl go⟩

end Checks.RegExpResultsAudit
