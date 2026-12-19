module

public import Ecma262.Runtime.ContainerIterators.Output

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open Collections ClosureIterators
open Enumeration (publish)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

/-- The mode determines the type of a live collection entry as well
as the public method, generator brand, prototype and result projection. -/
inductive Mode : Type → Type where
  | map (kind : IterKind) : Mode Value
  | set (pairs : Bool) : Mode Unit

namespace Mode

def tag : Mode α → ClosureIterators.Kind
  | .map _ => .map
  | .set _ => .set

def method : Mode α → Builtin
  | .map kind => .map (.iter kind)
  | .set pairs => .set (.iter pairs)

def successor : Mode α → Builtin
  | .map _ => .mapNext
  | .set _ => .setNext

def slot : Mode α → Cell → Option (Entries α)
  | .map _ => Cell.mapData
  | .set _ => Cell.setData

def readData : Mode α → ObjectId → Program (Entries α)
  | .map _ => mapEntries
  | .set _ => setEntries

def item : Mode α → Value → α → Yield
  | .map .key, k, _ => .item k
  | .map .value, _, v => .item v
  | .map .pair, k, v => .array k v
  | .set false, k, _ => .item k
  | .set true, k, _ => .array k k

def project (r : Realm) : Mode α → Value → α → Program Value
  | .map kind => mapResult r kind
  | .set pairs => setResult r pairs

def body (q : Mode α) (r : Realm) (o : ObjectId) : Nat → Step :=
  keyedBody r (q.readData o) (q.project r)

def observed (q : Mode α) (xs : Entries α) (cursor : Cursor) : Option Yield × Cursor :=
  let (entry,j) := Collections.next xs cursor
  (entry.map (fun (k,v) => q.item k v),j)

theorem map_observed (kind : IterKind) (xs : MapData) (cursor : Cursor) :
    (Mode.map kind).observed xs cursor = mapNext kind xs cursor := by
  cases kind <;> rfl

theorem set_observed (pairs : Bool) (xs : SetData) (cursor : Cursor) :
    (Mode.set pairs).observed xs cursor = setNext pairs xs cursor := by
  cases pairs <;> rfl

variable {h : Heap} {δ : Dispatch} {o result pairId : ObjectId} {c : Cell} {xs : Entries α}
    {q : Mode α} {i j : Nat} {k : Value} {v : α}

theorem read (found : h.objects o = some c) (data : q.slot c = some xs) :
    Runs δ h (q.readData o) h (.ok xs) := by
  cases q <;> refine .step (.read found) ?_ <;> simp only [slot] at data <;>
    simp only [Program.bind,data] <;> exact .done

theorem outputs (q : Mode α) (r : Realm) (k : Value) (v : α) :
    q.project r k v = materialize r (q.item k v) := by
  cases q with
  | map kind => cases kind <;> rfl
  | set pairs => cases pairs <;> rfl

theorem cursor (xs : Entries α) (i : Nat) :
    scan i xs = match firstLive i xs with
      | none => (none,.finished)
      | some (k,v,j) => (some (k,v),.active j) := by
  induction xs generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with _|⟨k,v⟩
    · exact ih (i+1)
    · rfl

/-- The saved index counts deleted slots. The next value is the first
surviving key in the *current* suffix. -/
theorem position (hit : Collections.next xs (.active i) = (some (k,v),.active j)) :
    firstLive i (xs.drop i) = some (k,v,j) ∧ i < j ∧
      CollectionKeys.keys (xs.drop i) = k :: CollectionKeys.keys (xs.drop j) := by
  obtain ⟨n,le,eq,_,keys⟩ := CollectionOrder.next_hit hit
  cases eq
  refine ⟨?_,by omega,keys⟩
  rw [Collections.next,cursor] at hit
  split at hit <;> cases hit
  assumption

theorem exhausted (endOf : Collections.next xs (.active i) = (none,.finished)) :
    firstLive i (xs.drop i) = none ∧ CollectionKeys.keys (xs.drop i) = [] := by
  refine ⟨?_,CollectionOrder.next_end endOf⟩
  rw [Collections.next,cursor] at endOf
  split at endOf <;> first | assumption | cases endOf

theorem complete (r : Realm) (found : h.objects o = some c) (data : q.slot c = some xs)
    (endOf : Collections.next xs (.active i) = (none,.finished)) :
    Runs δ h (Program.repeatFrom i (q.body r o)) h (.ok (Completion.normal none)) := by
  refine .loop (.stop ?_) .done
  unfold body keyedBody
  apply Runs.bind_normal (read found data)
  rw [(exhausted endOf).1]
  exact .done

theorem suspend (caller : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    (r : Realm) (found : h.objects o = some c) (data : q.slot c = some xs)
    (hit : Collections.next xs (.active i) = (some (k,v),.active j))
    (room : space h pairId (q.item k v))
    (fresh : (deliver r h pairId (q.item k v)).objects result = none) :
    Suspends (ecmaDispatch caller opts host policy) h (Program.repeatFrom i (q.body r o))
      (publish r (deliver r h pairId (q.item k v)) result (value pairId (q.item k v)) false)
      (.yielding (.object result)) (afterYield (q.body r o) j) := by
  refine .inLoop (resume := continueAt j) ?_
  unfold body keyedBody
  apply SimpleAudit.before (read found data)
  simp only [(position hit).1,outputs]
  apply SimpleAudit.before (delivered (TemplateAudit.ecma _ _ _ _) r _ room)
  unfold emit
  exact SimpleAudit.before (ContainerIterators.result caller opts host policy fresh r _ false) .yielded

end Mode
end Ecma262.Runtime.ContainerIterators
