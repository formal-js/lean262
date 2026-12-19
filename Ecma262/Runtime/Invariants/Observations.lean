module

public import Ecma262.Runtime.Laws

@[expose] public section

namespace Ecma262.Runtime.Invariants

/-- The index of Method fixes its normal return domain. Thus, for
example, a normal Construct returns an ObjectId, OwnPropertyKeys returns
a List Key, and GetOwnProperty can return only a fully populated Property
or absence. The last two Method constructors are implementation helpers. -/
def essential : Method α → Bool
  | .isArray | .protoCycle _ => false
  | _ => true

/-- One completed operation at the language boundary. Internal faults
must first be materialized as thrown ECMAScript values. -/
inductive Observation where
  | answer {α : Type} (target : ObjectId) (method : Method α) (result : Outcome α)

def normal (o : ObjectId) (m : Method α) (x : α) : Observation := .answer o m (.ok x)
def thrown (o : ObjectId) (m : Method α) (v : Value) : Observation :=
  .answer o m (.error (.thrown v))

/-- When a non-configurable property was observed, subsequent successful
definitions must leave all supplied attributes SameValue, apart from the
explicit writable data exception. Future GetOwnProperty results are
independently constrained by Descriptor.allowed, even in that exception.
Descriptor.merge leaves omitted fields alone. -/
def definitionPermitted (p : Property) (d : Descriptor) : Bool :=
  match p.fields with
  | .data _ true => true
  | _ => decide (d.merge p = p)

/-- The clauses conditioned on an earlier non-configurable own property.
Use the same SameValue predicates as proxy traps for Get and Set. -/
def respectsProperty (k : Key) (p : Property) : Method α → α → Bool
  | .own j, result => j != k || result.any (Descriptor.allowed p)
  | .defineOwn j d, ok => j != k || !ok || definitionPermitted p d
  | .has j, present => j != k || present
  | .get j _, v => j != k || Proxy.validGet v (some p)
  | .set j v _, ok => j != k || !ok || Proxy.validSet v (some p)
  | .delete j, ok => j != k || !ok
  | .ownKeys, keys => keys.contains k
  | _, _ => true

/-- Observations are indexed by target identity. Absence before the first
non-extensibility observation conveys no lasting information. A subsequent
OwnPropertyKeys result also excludes every key outside the reported domain.
The list of stable descriptors retains every observation, including the
transition from writable to non-writable. -/
structure History where
  closed : Bool := false
  prototype : Option (Option ObjectId) := none
  excluded : Key → Bool := fun _ => false
  stable : List (Key × Property) := []

def History.normalOK (s : History) : Method α → α → Bool
  | .setProto p, success => !success || s.prototype.all (· == p)
  | .extensible, result => !s.closed || !result
  | .own k, result => !s.excluded k || result.isNone
  | .defineOwn k _, success => !s.excluded k || !success
  | .ownKeys, keys => decide keys.Nodup && !keys.any s.excluded
  | _, _ => true

def History.accepts (s : History) (m : Method α) (result : Outcome α) : Bool :=
  essential m && match result with
  | .error (.thrown _) => true
  | .error _ => false
  | .ok x =>
    s.normalOK m x && s.stable.all fun (k,p) => respectsProperty k p m x

def History.learn (s : History) : Method α → α → History
  | .extensible, false | .prevent, true => {s with closed := true}
  | .getProto, p => if s.closed then {s with prototype := some p} else s
  | .own k, some p => if p.configurable then s else {s with stable := (k,p) :: s.stable}
  | .own k, none =>
    if s.closed then {s with excluded := fun j => j == k || s.excluded j} else s
  | .ownKeys, keys =>
    if s.closed then {s with excluded := fun j => !keys.contains j || s.excluded j} else s
  | _, _ => s

abbrev Ledger := ObjectId → History
def initial : Ledger := fun _ => {}

def advance (seen : Ledger) : Observation → Ledger
  | .answer o m (.ok x) => fun t => if t = o then (seen o).learn m x else seen t
  | .answer _ _ (.error _) => seen

def accepts (seen : Ledger) : Observation → Bool
  | .answer o m result => (seen o).accepts m result

/-- The draft says later GetPrototypeOf answers *should* agree after
non-extensibility is observed. Keep this recommendation independent of
the mandatory SetPrototypeOf restriction on successful changes. -/
def suggested (seen : Ledger) : Observation → Bool
  | .answer o .getProto (.ok p) => (seen o).prototype.all (· == p)
  | _ => true

def recommendationsFrom (seen : Ledger) : List Observation → Bool
  | [] => true
  | event :: rest => suggested seen event && recommendationsFrom (advance seen event) rest

def recommendations (events : List Observation) : Bool := recommendationsFrom initial events

theorem recommendations_append (seen : Ledger) (xs ys : List Observation) :
    recommendationsFrom seen (xs ++ ys) =
      (recommendationsFrom seen xs && recommendationsFrom (xs.foldl advance seen) ys) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => simp [recommendationsFrom,ih,Bool.and_assoc]

/-- Executable constraints determined by a finite observation history.
Facts requiring an actual heap or additional possible observations are
checked separately by the run obligations. -/
def checkFrom (seen : Ledger) : List Observation → Bool
  | [] => true
  | event :: rest => accepts seen event && checkFrom (advance seen event) rest

def check (events : List Observation) : Bool := checkFrom initial events

theorem check_append (seen : Ledger) (xs ys : List Observation) :
    checkFrom seen (xs ++ ys) =
      (checkFrom seen xs && checkFrom (xs.foldl advance seen) ys) := by
  induction xs generalizing seen with
  | nil => simp [checkFrom]
  | cons x xs ih => simp [checkFrom,ih,Bool.and_assoc]

theorem skip_other (seen : Ledger) (t o : ObjectId) (hne : t ≠ o)
    (m : Method α) (result : Outcome α) :
    advance seen (.answer o m result) t = seen t := by
  cases result <;> simp [advance,hne]

theorem closed_persists (s : History) (closed : s.closed = true)
    (m : Method α) (x : α) : (s.learn m x).closed = true := by
  cases m <;> try exact closed
  case extensible => cases x <;> simp [History.learn,closed]
  case prevent => cases x <;> simp [History.learn,closed]
  case getProto => simp [History.learn,closed]
  case own => cases x <;> simp [History.learn,closed] <;> split <;> simp [closed]
  case ownKeys => simp [History.learn,closed]

theorem forever_closed (seen : Ledger) (o : ObjectId) (events : List Observation)
    (closed : (seen o).closed = true) : (events.foldl advance seen o).closed = true := by
  induction events generalizing seen with
  | nil => exact closed
  | cons e es ih =>
    apply ih
    cases e with
    | answer t m result =>
      cases result with
      | error => exact closed
      | ok x =>
        simp only [advance]
        split
        · subst t
          exact closed_persists _ closed _ _
        · exact closed

theorem stable_persists (s : History) (k : Key) (p : Property) (old : (k,p) ∈ s.stable)
    (m : Method α) (x : α) : (k,p) ∈ (s.learn m x).stable := by
  cases m <;> try exact old
  case extensible => cases x <;> exact old
  case prevent => cases x <;> exact old
  case getProto => simp only [History.learn]; split <;> exact old
  case own => cases x <;> simp [History.learn] <;> split <;> simp [old]
  case ownKeys => simp only [History.learn]; split <;> exact old

theorem forever_stable (seen : Ledger) (o : ObjectId) (k : Key) (p : Property)
    (events : List Observation) (old : (k,p) ∈ (seen o).stable) :
    (k,p) ∈ (events.foldl advance seen o).stable := by
  induction events generalizing seen with
  | nil => exact old
  | cons e es ih =>
    apply ih
    cases e with
    | answer t m result =>
      cases result with
      | error => exact old
      | ok x =>
        simp only [advance]
        split
        · subst t
          exact stable_persists _ k p old _ _
        · exact old

/-- A single observed non-configurable property constrains all later
normal returns. The intervening events can include calls on the same
target, calls on other targets, and arbitrary thrown values. -/
theorem retained_observation (seen : Ledger) (o : ObjectId) (k : Key) (p : Property)
    (locked : p.configurable = false) (between after : List Observation)
    (m : Method α) (x : α)
    (ok : checkFrom seen (normal o (.own k) (some p) :: (between ++ normal o m x :: after)) = true) :
    respectsProperty k p m x = true := by
  have old : (k,p) ∈ (advance seen (normal o (.own k) (some p)) o).stable := by
    simp [advance,normal,History.learn,locked]
  have present := forever_stable _ o k p between old
  simp only [checkFrom,check_append,Bool.and_eq_true] at ok
  have permitted := ok.2.2.1
  simp only [accepts,normal,History.accepts,Bool.and_eq_true,List.all_eq_true] at permitted
  exact permitted.2.2 _ present

end Ecma262.Runtime.Invariants
