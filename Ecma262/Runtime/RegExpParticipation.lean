module

public import Ecma262.Runtime.RegExpParticipation.Hit
public import Ecma262.Runtime.RegExpResultsAudit
public import Ecma262.RegExp.Reader

@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

open RegExpResultsAudit (Name Layout MatchAt participating produce Room)
open RegExpResults (resultCaptureNames)
open RegExpExecAudit (Data)
variable {slots : Slots} {s : JSString} {result : MatchResult} {ns : List Name}
    {u v : Bool} {source : Source}

theorem participation (ok : ParsePattern slots.annexB source u v (some slots.pattern))
    (hit : RegExp.matchAt slots s k = some (some result))
    (names : resultCaptureNames slots.pattern = some ns) :
    (participating result.captures ns).Nodup := by
  obtain ⟨_,complete⟩ := layout ok hit
  cases complete.names.symm.trans names
  exact complete.valid.unique

/-- The same layout theorem applies when the first successful position
is reached after any number of failed attempts. -/
theorem first_layout (ok : Escape.parses slots slots.source slots.pattern)
    (hit : MatchAt s slots i j result) : ∃ ns, Layout s slots.pattern result ns :=
  layout ok (RegExpExecAudit.first_hit hit).2.2.1

variable {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn : ObjectId} {h f : Heap} {c : Cell}
    {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Every actual first hit of an initialized RegExp carries the exact
capture layout required for result materialization. No assumption about
the returned capture list, duplicate names or decoded names. -/
theorem public_iff (entry : PromiseAudit.Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (ok : Escape.parses slots slots.source slots.pattern)
    (hit : MatchAt s slots i j result) :
    ∃ names, Layout s slots.pattern result names ∧
      ∀ f out, Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out ↔
        slots.start s j ≤ result.stop ∧
          ∃ z a, RegExpResultsAudit.execOutput r s (slots.start s j) result slots names
            (RegExpExecAudit.Bare.recorded (WeakConstructors.enter h r fn) obj c slots result.stop) z a ∧
            f = RegExpExecAudit.Reentry.back z h.contexts ∧ out = .ok (.object a) := by
  obtain ⟨names,legal⟩ := first_layout ok hit
  obtain ⟨witness⟩ := PatternAudit.hit (RegExpExecAudit.first_hit hit).2.2.1
  refine ⟨names,legal,?_⟩
  intro f out
  rw [RegExpResultsAudit.public_iff entry read small found legal hit,and_iff_left witness.endBound]

theorem public_exists_iff (entry : PromiseAudit.Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (ok : Escape.parses slots slots.source slots.pattern)
    (hit : MatchAt s slots i j result) (space : Room h) :
    (∃ f out, Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out) ↔
      slots.start s j ≤ result.stop := by
  obtain ⟨_,complete⟩ := first_layout ok hit
  exact RegExpResultsAudit.executable_iff entry read small found
    (parsed_shape ok).2 complete.names complete.valid.names complete.valid.unique hit space

/-- A successful matcher answer can be packaged with a layout without
any search for proofs or choice of a witness. -/
def checked (slots : Slots) (s : JSString) (i : Nat)
    (ok : Escape.parses slots slots.source slots.pattern)
    (result : MatchResult) (hit : RegExp.matchAt slots s i = some (some result)) :
    {ns : List Name // Layout s slots.pattern result ns} :=
  match e : resultCaptureNames slots.pattern with
  | some ns => ⟨ns,by
      obtain ⟨_,complete⟩ := layout ok hit
      cases complete.names.symm.trans e
      exact complete⟩
  | none => False.elim (by
      obtain ⟨_,complete⟩ := layout ok hit
      rw [complete.names] at e
      contradiction)

end Ecma262.Runtime.RegExpParticipation
