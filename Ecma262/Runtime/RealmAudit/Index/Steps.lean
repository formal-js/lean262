module

public import Ecma262.Runtime.RealmAudit

@[expose] public section

namespace Ecma262.Runtime.RealmAudit.Index
open StandardObjects RealmStages
set_option maxRecDepth 8192

/-- Eleven binary levels distinguish every address used by a default
initialization. Leaves retain a map on the remaining high bits, so
the correctness theorem applies to every natural address. -/
inductive Tree where
  | vacant
  | branch (left right : Tree)
  | leaf (read : Nat → Option Cell)

def left : Tree → Tree
  | .branch l _ => l
  | _ => .vacant

def right : Tree → Tree
  | .branch _ r => r
  | _ => .vacant

def atLeaf : Tree → Nat → Option Cell
  | .leaf f => f
  | _ => fun _ => none

def get : Nat → Tree → Nat → Option Cell
  | 0, t, i => atLeaf t i
  | d+1,t,i => if i % 2 = 0 then get d (left t) (i/2) else get d (right t) (i/2)

def put : Nat → Tree → Nat → Cell → Tree
  | 0,t,i,c => .leaf (fun j => if j = i then some c else atLeaf t j)
  | d+1,t,i,c =>
    if i%2 = 0 then .branch (put d (left t) (i/2) c) (right t)
    else .branch (left t) (put d (right t) (i/2) c)

theorem get_put (d : Nat) (t : Tree) (i j : Nat) (c : Cell) :
    get d (put d t i c) j = if j = i then some c else get d t j := by
  induction d generalizing t i j with
  | zero => rfl
  | succ d ih =>
    simp only [get,put]
    split <;> split <;> simp only [show ∀ a b, left (.branch a b) = a from fun _ _ => rfl,
      show ∀ a b, right (.branch a b) = b from fun _ _ => rfl,ih] <;>
      (repeat' split) <;> first | rfl | omega

/-- A memoized projection of a state, preserving even the hidden heap
effects of repeated writes such as enumeration tracking. Only the
object map is indexed separately. The flags record whether every new
callable has a verified origin and whether the global environment has
been created. Neither flag changes which actions succeed. -/
structure View where
  base : Heap
  origin : ObjectId → Option Cell
  items : Tree
  next : Nat
  eligible : Bool
  registered : Bool

def read (s : View) (o : ObjectId) : Option Cell :=
  match get 11 s.items o.id with
  | some c => some c
  | none => s.origin o

def state (s : View) : State :=
  ⟨{s.base with objects := read s},s.next⟩

/-- Initially reads fall through to the snapshot after the Error family. -/
def start (s : State) : View :=
  ⟨s.heap,s.heap.objects,.vacant,s.next,true,false⟩

def update (s : View) (h : Heap) (o : ObjectId) (c : Cell) : View :=
  {s with base := h, items := put 11 s.items o.id c}

theorem start_eq (s : State) : state (start s) = s := by
  have empty (d : Nat) (i : Nat) : get d Tree.vacant i = none := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => simp [get,left,right,ih]
  have eq : read (start s) = s.heap.objects := by funext o; simp [read,start,empty]
  unfold state
  rw [eq]
  rfl

theorem update_eq (s : View) (h : Heap) (o : ObjectId) (c : Cell)
    (valid : ∀ i, h.objects i = if i = o then some c else read s i) :
    state (update s h o c) = ⟨h,s.next⟩ := by
  have eq : read (update s h o c) = h.objects := by
    funext i
    rw [valid]
    cases i
    cases o
    simp only [read,update,get_put,ObjectId.mk.injEq]
    rename_i m n
    by_cases e : m = n <;> simp only [e,↓reduceIte]
  unfold state
  rw [eq]
  rfl

/-- Named built-ins and restricted functions get their realm from
construction. The unrestricted object action is accepted as evidence
of ownership only for a non-callable cell. -/
def insert (s : View) (r : Realm) (e : Entry) : View :=
  let fresh := match e with
    | .object _ c => !c.callable
    | _ => true
  {update s (e.writes r (state s).heap) e.id (e.cell r) with eligible := s.eligible && fresh}

theorem insert_eq (s : View) (r : Realm) (e : Entry) :
    state (insert s r e) = ⟨e.writes r (state s).heap,s.next⟩ := by
  change state (update s (e.writes r (state s).heap) e.id (e.cell r)) = _
  apply update_eq
  intro i
  cases e <;> simp only [Entry.writes,Entry.id,Entry.cell,freezeWrites,
    StandardObjects.initialized,Heap.set] <;>
      split <;> simp_all only [↓reduceIte,show (state s).heap.objects = read s from rfl]

def bump (s : View) : View := {s with next := s.next + 1}

theorem bump_eq (s : View) : state (bump s) = ⟨(state s).heap,s.next+1⟩ := rfl

def newFn (s : View) (r : Realm) (op : Builtin) (n : Nat) (name : JSString) : View :=
  bump (insert s r (.function ⟨s.next⟩ op r.functionProto n name))

theorem newFn_eq (s : View) (r : Realm) (op : Builtin) (n : Nat) (name : JSString) :
    state (newFn s r op n name) = ⟨StandardObjects.initialized (state s).heap r
      ⟨s.next⟩ op r.functionProto n name name,s.next+1⟩ := by
  rw [newFn,bump_eq,insert_eq]
  rfl

def store (s : View) (o : ObjectId) (c : Cell) : View :=
  update s ((state s).heap.set o c) o c

theorem store_eq (s : View) (o : ObjectId) (c : Cell) :
    state (store s o c) = ⟨(state s).heap.set o c,s.next⟩ :=
  update_eq s _ _ _ fun _ => rfl

def write (s : View) (o : ObjectId) (k : Key) (v : Value) (w cfg : Bool) : Option View :=
  match read s o with
  | none => none
  | some c =>
    if (ordinaryTarget c || extraTarget c k) && (c.base.own k).isNone
    then some (store s o (data c k v w cfg))
    else none

theorem write_eq (s : View) (o : ObjectId) (k : Key) (v : Value) (w cfg : Bool) :
    (write s o k v w cfg).map state = (state s).write o k v w cfg := by
  unfold write State.write
  rw [show (state s).heap.objects = read s from rfl]
  cases read s o <;> simp only [Option.map_none]
  split
  · rw [Option.map_some,store_eq]; rfl
  · rfl

def prefixed (r : Realm) (s : View) (op : Builtin) (n : Nat)
    (pre raw : JSString) : Option View :=
  let us := pre.val ++ [32] ++ raw.val
  if valid : us.length < 2^53 then some (newFn s r op n ⟨us,valid⟩)
  else none

theorem prefixed_eq (r : Realm) (s : View) (op : Builtin) (n : Nat) (pre raw : JSString) :
    (prefixed r s op n pre raw).map state = (state s).prefixed r op n pre raw := by
  simp only [prefixed,State.prefixed]
  split
  · rw [Option.map_some,newFn_eq]; rfl
  · rfl

def setAccessor (s : View) (o : ObjectId) (k : Key) (g : ObjectId)
    (setter : Option ObjectId) : Option View :=
  match read s o with
  | none => none
  | some c =>
    if ordinaryTarget c && (c.base.own k).isNone
    then some (store s o (accessorCell c k g setter)) else none

theorem setAccessor_eq (s : View) (o : ObjectId) (k : Key) (g : ObjectId)
    (setter : Option ObjectId) :
    (setAccessor s o k g setter).map state = (state s).setAccessor o k g setter := by
  unfold setAccessor State.setAccessor
  rw [show (state s).heap.objects = read s from rfl]
  cases read s o <;> simp only [Option.map_none]
  split
  · rw [Option.map_some,store_eq]; rfl
  · rfl

def addAccessor (r : Realm) (s : View) (o : ObjectId) (k : Key) (name : JSString)
    (getter : Builtin) (setter : Option Builtin) : Option View := do
  let t ← prefixed r s getter 0 (lit "get") name
  match setter with
  | none => setAccessor t o k ⟨s.next⟩ none
  | some code =>
    let u ← prefixed r t code 1 (lit "set") name
    setAccessor u o k ⟨s.next⟩ (some ⟨t.next⟩)

theorem addAccessor_eq (r : Realm) (s : View) (o : ObjectId) (k : Key) (name : JSString)
    (getter : Builtin) (setter : Option Builtin) :
    (addAccessor r s o k name getter setter).map state =
      (state s).accessor r o k name getter setter := by
  unfold addAccessor State.accessor
  rw [← prefixed_eq]
  cases prefixed r s getter 0 (lit "get") name with
  | none => rfl
  | some t =>
    cases setter with
    | none => exact setAccessor_eq _ _ _ _ _
    | some code =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,← prefixed_eq]
      cases prefixed r t code 1 (lit "set") name
      · rfl
      · exact setAccessor_eq _ _ _ _ _

def exec (r : Realm) (s : View) : Step → Option View
  | .allocate e =>
    if (read s e.id).isNone && decide (e.id.id < s.next) then some (insert s r e) else none
  | .accessor o k name getter setter => addAccessor r s o k name getter setter
  | .put o k v w cfg => write s o k v w cfg
  | .method o k name n op w cfg =>
    write (newFn s r op n name) o k (.object ⟨s.next⟩) w cfg

theorem exec_eq (r : Realm) (s : View) (step : Step) :
    (exec r s step).map state = check r (state s) step := by
  cases step with
  | allocate e =>
    simp only [exec,check,show (state s).heap.objects = read s from rfl,
      show (state s).next = s.next from rfl]
    split
    · rw [Option.map_some,insert_eq]
    · rfl
  | method => simp only [exec,check,write_eq,newFn_eq]; rfl
  | accessor => apply addAccessor_eq
  | put => apply write_eq

def execAll (r : Realm) (s : View) : List Step → Option View
  | [] => some s
  | x::xs => (exec r s x).bind fun t => execAll r t xs

theorem execAll_eq (r : Realm) (s : View) (xs : List Step) :
    (execAll r s xs).map state = checkAll r (state s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [execAll,checkAll,← exec_eq]
    cases exec r s x
    · rfl
    · exact ih _

def AllOwned (r : Realm) (h : Heap) : Prop :=
  ∀ i c, h.objects i = some c → c.callable = true → c.realm = some r

/-- No comparison of host policy functions is needed. Recover
the owner and environment parts of the report, and keep both record
maps unchanged throughout the standard initialization. -/
def Ready (r : Realm) (before : Heap) (s : View) : Prop :=
  (s.eligible = true → AllOwned r (state s).heap) ∧
  (s.registered = true →
    (state s).heap.envs r.globalEnv = some (.global (.create r.globalObject r.globalObject))) ∧
  (state s).heap.modules = before.modules ∧ (state s).heap.scripts = before.scripts

variable {r : Realm} {before : Heap} {s t : View}

theorem Ready.bumped (good : Ready r before s) : Ready r before (bump s) := good

theorem Ready.store (good : Ready r before s) {o : ObjectId} {c : Cell}
    (owner : s.eligible = true → c.callable = true → c.realm = some r) :
    Ready r before (store s o c) := by
  unfold Ready
  rw [store_eq]
  refine ⟨?_,good.2⟩
  intro ok i x found isFn
  by_cases e : i = o
  · subst i
    rw [Heap.get_set] at found
    cases found
    exact owner ok isFn
  · rw [Heap.get_other _ _ _ _ e] at found
    exact good.1 ok _ _ found isFn

theorem Ready.inserted (good : Ready r before s) (e : Entry) : Ready r before (insert s r e) := by
  refine ⟨?_,?_⟩
  · intro ok i x found isFn
    have valid := (Bool.and_eq_true_iff.mp ok).1
    rw [insert_eq] at found
    by_cases h : i = e.id
    · subst i
      cases e with
      | object o c =>
        change ((state s).heap.set o c).objects o = _ at found
        rw [Heap.get_set] at found
        cases found
        simp [insert,isFn] at ok
      | function =>
        simp only [Entry.id,Entry.writes,StandardObjects.initialized,Heap.get_set] at found
        cases found; rfl
      | restricted =>
        simp only [Entry.id,Entry.writes,freezeWrites,Heap.get_set] at found
        cases found; rfl
    · apply good.1 valid i x _ isFn
      cases e <;> simp only [Entry.id,Entry.writes,freezeWrites,StandardObjects.initialized] at h found <;>
        simpa only [Heap.get_other _ _ _ _ h] using found
  · rw [insert_eq]
    cases e <;> exact good.2

theorem Ready.fn (good : Ready r before s) (op : Builtin) (n : Nat) (name : JSString) :
    Ready r before (newFn s r op n name) :=
  (good.inserted _).bumped

theorem Ready.written (good : Ready r before s) (ok : write s o k v w cfg = some t) :
    Ready r before t := by
  unfold write at ok
  split at ok <;> try contradiction
  rename_i c found
  split at ok <;> try contradiction
  cases ok
  exact good.store fun yes => good.1 yes o c found

theorem Ready.updated (good : Ready r before s) (ok : setAccessor s o k g setter = some t) :
    Ready r before t := by
  unfold setAccessor at ok
  split at ok <;> try contradiction
  rename_i c found
  split at ok <;> try contradiction
  cases ok
  exact good.store fun yes => good.1 yes o c found

theorem Ready.pref (good : Ready r before s) (ok : prefixed r s op n pre raw = some t) :
    Ready r before t := by
  simp only [prefixed] at ok
  split at ok <;> try contradiction
  cases ok
  exact good.fn _ _ _

theorem Ready.accessor (good : Ready r before s) (ok : addAccessor r s o k name g setter = some t) :
    Ready r before t := by
  simp only [addAccessor,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨u,eq,rest⟩ := ok
  have live := good.pref eq
  cases setter with
  | none => exact live.updated rest
  | some setter =>
    obtain ⟨_,next,fin⟩ := Option.bind_eq_some_iff.mp rest
    exact (live.pref next).updated fin

theorem Ready.step (good : Ready r before s) (ok : exec r s x = some t) : Ready r before t := by
  cases x with
  | allocate e =>
    simp only [exec] at ok
    split at ok <;> try contradiction
    cases ok
    exact good.inserted _
  | method => exact (good.fn _ _ _).written ok
  | put => exact good.written ok
  | accessor => exact good.accessor ok

theorem Ready.steps (good : Ready r before s) (ok : execAll r s xs = some t) : Ready r before t := by
  induction xs generalizing s with
  | nil => cases ok; exact good
  | cons x xs ih =>
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (good.step step) rest

end Ecma262.Runtime.RealmAudit.Index
