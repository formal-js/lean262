module

public import Ecma262.Runtime.ProxyReentry.History
public import Ecma262.Runtime.ProxyAudit.Reentrant

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Invariants InvariantAudit
variable {act : Response} {h i f : Heap} {s : Invariants.History} {a : Trap} {t u : ObjectId}
  {v : Value} {k j : Key} {old : Option Property} {p b : Property} {m : Method α} {x : α}

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {proxy : ObjectId} {obj : Cell} {keys : List Key}
local notation "D" => ecmaDispatch initial opts host policy

theorem revoked_no_own (found : f.objects proxy = some obj) (tag : obj.flavor = .proxy none)
    (bare : obj.typedArray = none) (k : Key) : ¬ observableOwn D f proxy k := by
  rintro ⟨_,_,run⟩
  have clash := ((post_iff found tag bare (.own k) rfl).mp run).2
  contradiction

/-- The stronger post-state modal check is not an unconditional consequence
of the trap algorithms. A completed ownKeys can revoke the proxy in a
getter during lookup. Further descriptor probes then throw. -/
theorem revoked_keys (found : f.objects proxy = some obj) (tag : obj.flavor = .proxy none)
    (bare : obj.typedArray = none) :
    closedResult D h f proxy .ownKeys keys ↔ keys = [] := by
  constructor
  · intro same
    cases keys with
    | nil => rfl
    | cons k rest => exact (revoked_no_own found tag bare k ((same k).mp (.head _))).elim
  rintro rfl k
  exact ⟨fun mem => False.elim (List.not_mem_nil mem),fun bad =>
    False.elim (revoked_no_own found tag bare k bad)⟩

/-- Only the *saved target* is queried after a missing handler method.
A nonempty result survives the lookup's revocation even though the modal
check against the revoked identity fails. -/
theorem forwarded_keys {handler : Cell} {rev : ObjectId} {e b : Bool} {setter : Accessor}
    (present : h.objects proxy = some obj) (active : obj.flavor = .proxy (some (t,u)))
    (plain : obj.typedArray = none) (found : h.objects u = some handler)
    (tag : handler.flavor = .ordinary) (bare : handler.typedArray = none)
    (getter : handler.base.own (key "ownKeys") = some ⟨.accessor (some rev) setter,e,b⟩)
    (live : h.objects rev = some (revoker r proxy)) (ne : rev ≠ proxy)
    (forward : Runs D (cleared h rev proxy (revoker r proxy) obj) (invoke t .ownKeys)
      (cleared h rev proxy (revoker r proxy) obj) (.ok keys)) :
    let final := cleared h rev proxy (revoker r proxy) obj
    Runs D h (invoke proxy .ownKeys) final (.ok keys) ∧
      (closedResult D h final proxy .ownKeys keys ↔ keys = []) := by
  intro final
  refine ⟨(during_lookup (action := Proxy.ownKeys) present active plain found tag bare rfl getter live ne).mpr forward,?_⟩
  exact revoked_keys (after_clear h (revoker r proxy) obj ne active).1 rfl plain
end Ecma262.Runtime.ProxyReentry
