module

public import Ecma262.CollectionKeys.Weak
public import Ecma262.Runtime.ReferenceRecords.Private

@[expose] public section

namespace Ecma262.CollectionKeys.Methods
open Collections Ecma262.Runtime

variable {α : Type} {h m f : Heap} {δ : Dispatch} {o : ObjectId} {c : Cell}
  {out : Outcome Value} {k : Value}

theorem read_at (found : h.objects o = some c) {next : Cell → Program α} {answer} :
    Runs δ h (Program.bind (read o) next) f answer ↔ Runs δ h (next c) f answer := by
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,record,rest⟩|⟨_,record,_⟩)
    · obtain ⟨_,obj,rfl,eq⟩ := EnvironmentRecords.issued record
      cases eq; cases Option.some.inj (obj.symm.trans found); exact rest
    · obtain ⟨_,_,_,eq⟩ := EnvironmentRecords.issued record
      contradiction
  · exact fun run => .inl ⟨_,_,.step (.read found) .done,run⟩

theorem write_at (found : h.objects o = some c) {new : Cell}
    {next : Unit → Program α} {answer} :
    Runs δ h (Program.bind (write o new) next) f answer ↔
      Runs δ (h.set o new) (next ()) f answer := by
  change ReferenceRecords.run _ (Program.bind _ _) _ _ _ ↔ _
  rw [ReferenceRecords.run_bind,ReferenceRecords.run_write]
  simp [ReferenceRecords.followed,ReferenceRecords.writeSlot,found,ReferenceRecords.run]
  exact ⟨fun ⟨_,r⟩ => r,fun r => ⟨(),r⟩⟩

theorem weak_at {next : Bool → Program α} {answer} :
    Runs δ h (Program.bind (canBeHeldWeakly k) next) f answer ↔
      Runs δ h (next (Identity.language h k)) f answer := by
  rw [Conventions.question_iff]
  cases allowed : Identity.language h k <;> simp [Identity.weak_iff,allowed]

theorem done_bind (v : α) (k : α → Program β) :
    Program.bind (Program.done v) k = k v := Runtime.Program.done_bind v k

theorem finish {result : Outcome α} {answer} :
    Runs δ h (.endWith result) f answer ↔ f = h ∧ answer = result :=
  EnvironmentRecords.finish_iff

/-- A reply is independent of every entry except the key presented by
the caller. An accepted computed operation is handled separately since
it may call back into the program. -/
inductive Reply (α : Type) where
  | done (result : Outcome Value)
  | remove
  | store (payload : α) (result : Value)

def mapReply (op : WeakMapMethod) (recv v : Value) (allowed : Bool)
    (atKey : Option Value) : Option (Reply Value) :=
  if !allowed then
    match op with
    | .delete | .has => some (.done (.ok (.boolean false)))
    | .get => some (.done (.ok .undefined))
    | _ => some (.done (.error (.fault .typeError)))
  else
    match op with
    | .delete => some (if atKey.isSome then .remove else .done (.ok (.boolean false)))
    | .get => some (.done (.ok (atKey.getD .undefined)))
    | .getOrInsert =>
      some (match atKey with | some w => .done (.ok w) | none => .store v v)
    | .has => some (.done (.ok (.boolean atKey.isSome)))
    | .set => some (.store v recv)
    | .getOrInsertComputed => none

def setReply (op : WeakSetMethod) (recv : Value) (allowed present : Bool) : Reply Unit :=
  if !allowed then
    match op with
    | .add => .done (.error (.fault .typeError))
    | _ => .done (.ok (.boolean false))
  else
    match op with
    | .delete => if present then .remove else .done (.ok (.boolean false))
    | .has => .done (.ok (.boolean present))
    | .add => if present then .done (.ok recv) else .store () recv

def Reply.outcome : Reply α → Outcome Value
  | .done result => result
  | .remove => .ok (.boolean true)
  | .store _ v => .ok v

def Reply.entries (xs : Entries α) (k : Value) : Reply α → Entries α
  | .done _ => xs
  | .remove => (delete k xs).2
  | .store v _ => put k v xs

def Reply.finish (writeCell : Entries α → Cell) (h : Heap) (o : ObjectId)
    (xs : Entries α) (k : Value) (reply : Reply α) : Heap :=
  match reply with
  | .done _ => h
  | _ => h.set o (writeCell (reply.entries xs k))

def mapCell (c : Cell) (xs : MapData) := {c with weakMapStorage := some (.load xs)}
def setCell (c : Cell) (xs : SetData) := {c with weakSetStorage := some (.load xs)}

theorem set_iff {xs : SetData} (found : h.objects o = some c) (slot : c.weakSetData = some xs)
    (op : WeakSetMethod) (args : List Value) :
    let key := argument args 0
    let reply := setReply op (.object o) (Identity.language h key) (has xs key)
    Runs δ h (weakSetMethod op (.object o) args) f out ↔
      f = reply.finish (setCell c) h o xs key ∧ out = reply.outcome := by
  dsimp only
  simp only [weakSetMethod,requireObject,Bind.bind,done_bind,read_at found,slot,weak_at]
  cases eligible : Identity.language h (argument args 0) with
  | false => cases op <;> exact finish
  | true =>
    have eq := eligible_canon eligible
    cases op <;> simp only [setReply,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      (delete_result xs (argument args 0)).1]
    case has => exact finish
    case add =>
      split
      · exact finish
      · rename_i miss
        have no := absent_iff.mpr (mt has_iff.mpr miss)
        rw [write_at found]
        simp only [Reply.finish,Reply.entries,put_miss no,eq]
        exact finish
    case delete =>
      cases has xs (argument args 0) <;> simp only [Bool.false_eq_true,↓reduceIte,write_at found]
      all_goals exact finish

theorem map_iff {xs : MapData} (found : h.objects o = some c) (slot : c.weakMapData = some xs)
    (op : WeakMapMethod) (args : List Value) {reply : Reply Value}
    (simple : mapReply op (.object o) (argument args 1) (Identity.language h (argument args 0))
      (lookup (argument args 0) xs) = some reply) :
    Runs δ h (weakMapMethod op (.object o) args) f out ↔
      f = reply.finish (mapCell c) h o xs (argument args 0) ∧ out = reply.outcome := by
  simp only [weakMapMethod,requireObject,Bind.bind,done_bind,read_at found,slot,weak_at]
  cases eligible : Identity.language h (argument args 0) with
  | false =>
    rw [eligible] at simple
    cases op <;> cases simple <;> exact finish
  | true =>
    rw [eligible] at simple
    have eq := eligible_canon eligible
    cases op <;> simp only [mapReply,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      (delete_result xs (argument args 0)).1] at simple ⊢
    case getOrInsertComputed => contradiction
    case get => cases simple; exact finish
    case has => cases simple; exact finish
    case set => cases simple; rw [write_at found]; exact finish
    case getOrInsert =>
      cases hit : lookup (argument args 0) xs <;> rw [hit] at simple <;> cases simple
      · simp only [write_at found,Reply.finish,Reply.entries,put_miss hit,eq]
        exact finish
      · exact finish
    case delete =>
      unfold has
      cases seen : (lookup (argument args 0) xs).isSome <;> rw [seen] at simple <;>
        cases simple <;> simp only [Bool.false_eq_true,↓reduceIte,write_at found] <;> exact finish

/-- Computed lookups test callability before deciding whether to
enter user code even on a hit. The key passed on a miss is precisely
the caller's already-admissible key. -/
theorem computed_iff {xs : MapData} (found : h.objects o = some c)
    (slot : c.weakMapData = some xs) (args : List Value)
    (eligible : Identity.language h (argument args 0) = true) :
    Runs δ h (weakMapMethod .getOrInsertComputed (.object o) args) f out ↔
      Runs δ h (do
        unless ← isCallable (argument args 1) do return ← .raise .typeError
        if let some v := lookup (argument args 0) xs then return v
        weakMapCompute o (argument args 0) (argument args 1)) f out := by
  simp only [weakMapMethod,requireObject,Bind.bind,done_bind,read_at found,slot,weak_at,
    eligible,↓reduceIte]
  rfl

/-- The former assertion resolved a full list. Resolve the storage slot
instead, to avoid materializing that list before the callback's second
search. The successful, missing-slot and abrupt runs agree. -/
theorem callback_resolve (callback : Value) :
    Runs δ h (weakMapCompute o k callback) f out ↔
    Runs δ h (do
      let v ← call callback .undefined [k]
      let d ← read o
      let xs ← required d.weakMapData
      write o (mapCell d (put k v xs))
      return v) f out := by
  simp only [weakMapCompute,Bind.bind]
  rw [Conventions.question_iff,Conventions.question_iff]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨m,v,run,tail⟩
    cases tail with
    | step cmd next =>
      obtain ⟨d,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases next with
      | step resolve after =>
        obtain ⟨slot,present,rfl,rfl⟩ := EnvironmentRecords.evidence resolve
        refine ⟨_,v,run,.step (.read live) ?_⟩
        simp only [Program.bind,Cell.weakMapData,present,Option.map_some]
        exact .step .resolve after
  · rintro ⟨m,v,run,tail⟩
    cases tail with
    | step cmd next =>
      obtain ⟨d,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases next with
      | step resolve after =>
        obtain ⟨xs,present,rfl,rfl⟩ := EnvironmentRecords.evidence resolve
        obtain ⟨slot,found,rfl⟩ := Option.map_eq_some_iff.mp present
        refine ⟨_,v,run,.step (.read live) ?_⟩
        simp only [Program.bind,found]
        exact .step .resolve after

theorem callback_iff (callback : Value) :
    Runs δ h (weakMapCompute o k callback) f out ↔
      (∃ m v d xs, Runs δ h (call callback .undefined [k]) m (.ok v) ∧
        m.objects o = some d ∧ d.weakMapData = some xs ∧
        f = m.set o (mapCell d (put k v xs)) ∧ out = .ok v) ∨
      ∃ err, Runs δ h (call callback .undefined [k]) f (.error err) ∧ out = .error err := by
  rw [callback_resolve]
  simp only [Bind.bind]
  rw [Conventions.question_iff]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨m,v,run,tail⟩
    cases tail with
    | step cmd next =>
      obtain ⟨d,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases next with
      | step resolve after =>
        obtain ⟨xs,slot,rfl,rfl⟩ := EnvironmentRecords.evidence resolve
        change Runs δ _ (Program.bind (write o (mapCell d (put k v xs))) (fun _ => .done v))
          f out at after
        rw [write_at live,Program.done,finish] at after
        exact ⟨_,v,d,xs,run,live,slot,after⟩
  · rintro ⟨m,v,d,xs,run,live,slot,rfl,rfl⟩
    refine ⟨m,v,run,.step (.read live) ?_⟩
    simp only [Program.bind,slot]
    exact .step .resolve (.step (.write live) .done)

/-- The query effect of a reply at every other key is the identity,
including signed-zero classes. Reading the queried class observes
exactly the new payload or absence. -/
theorem Reply.lookup {xs : Entries α} (ok : Valid xs) (reply : Reply α) (k l : Value) :
    Collections.lookup l (reply.entries xs k) =
      if k.sameValueZero l then
        match reply with
        | .done _ => Collections.lookup k xs
        | .remove => none
        | .store v _ => some v
      else Collections.lookup l xs := by
  cases reply with
  | done =>
    split
    · rename_i same
      exact (lookup_congr xs same).symm
    · rfl
  | remove => exact ok.lookup_deleted k l
  | store => exact lookup_updated _ _ _ _

theorem Reply.preserved {xs : Entries α} {reply : Reply α} (ok : Weak h xs)
    (store : ∀ v result, reply = .store v result → Identity.language h k = true)
    (writeCell : Entries α → Cell) (o : ObjectId) :
    Weak (reply.finish writeCell h o xs k) (reply.entries xs k) := by
  cases reply with
  | done => exact ok
  | remove => exact (ok.erase k).at_heap rfl
  | store v result => exact (ok.insert (store v result rfl) v).at_heap rfl

theorem set_preserves {xs : SetData} (ok : Weak h xs)
    (found : h.objects o = some c) (slot : c.weakSetData = some xs)
    {op : WeakSetMethod} {args : List Value}
    (run : Runs δ h (weakSetMethod op (.object o) args) f out) :
    let key := argument args 0
    let reply := setReply op (.object o) (Identity.language h key) (has xs key)
    ∃ d, f.objects o = some d ∧ d.weakSetData = some (reply.entries xs key) ∧
      Weak f (reply.entries xs key) ∧ out = reply.outcome := by
  intro key reply
  obtain ⟨rfl,eq⟩ := (set_iff found slot op args).mp run
  have allowed : ∀ v result, reply = .store v result → Identity.language h key = true := by
    intro v result store
    unfold reply setReply at store
    cases flag : Identity.language h key
    · rw [flag] at store; cases op <;> contradiction
    · rfl
  have preserved := Reply.preserved ok allowed (setCell c) o
  have installed (p : Reply Unit) :
      ∃ d, (p.finish (setCell c) h o xs key).objects o = some d ∧
        d.weakSetData = some (p.entries xs key) := by
    cases p with
    | done => exact ⟨_,found,slot⟩
    | remove | store => exact ⟨_,Heap.get_set ..,rfl⟩
  obtain ⟨d,live,data⟩ := installed reply
  exact ⟨d,live,data,preserved,eq⟩

theorem map_preserves {xs : MapData} (ok : Weak h xs)
    (found : h.objects o = some c) (slot : c.weakMapData = some xs)
    {op : WeakMapMethod} {args : List Value} {reply : Reply Value}
    (simple : mapReply op (.object o) (argument args 1) (Identity.language h (argument args 0))
      (lookup (argument args 0) xs) = some reply)
    (run : Runs δ h (weakMapMethod op (.object o) args) f out) :
    let key := argument args 0
    ∃ d, f.objects o = some d ∧ d.weakMapData = some (reply.entries xs key) ∧
      Weak f (reply.entries xs key) ∧ out = reply.outcome := by
  intro key
  obtain ⟨rfl,eq⟩ := (map_iff found slot op args simple).mp run
  have allowed : ∀ v result, reply = .store v result → Identity.language h key = true := by
    rintro v result rfl
    cases flag : Identity.language h key
    · unfold key at flag
      rw [flag] at simple; cases op <;> simp [mapReply] at simple
    · rfl
  have preserved := Reply.preserved ok allowed (mapCell c) o
  have installed (p : Reply Value) :
      ∃ d, (p.finish (mapCell c) h o xs key).objects o = some d ∧
        d.weakMapData = some (p.entries xs key) := by
    cases p with
    | done => exact ⟨_,found,slot⟩
    | remove | store => exact ⟨_,Heap.get_set ..,rfl⟩
  obtain ⟨d,live,data⟩ := installed reply
  exact ⟨d,live,data,preserved,eq⟩

/-- In an arbitrary dispatch an external action may change the
registry. Revalidate this premise at the callback's actual end heap.
Object keys satisfy the premise independently of the registry. -/
theorem callback_preserves {xs : MapData} {v cb : Value}
    (called : Runs δ h (call cb .undefined [k]) m (.ok v))
    (found : m.objects o = some c) (slot : c.weakMapData = some xs)
    (ok : Weak m xs) (eligible : Identity.language m k = true) :
    let final := m.set o (mapCell c (put k v xs))
    Runs δ h (weakMapCompute o k cb) final (.ok v) ∧
      Weak final (put k v xs) ∧ lookup k (put k v xs) = some v :=
  ⟨(callback_iff _).mpr (.inl ⟨_,_,_,_,called,found,slot,rfl,rfl⟩),
    (ok.insert eligible v).at_heap rfl,lookup_put ..⟩

/-- No direct reply exposes any other entry. This includes the
decision whether to enter the computed callback path. -/
theorem map_indistinguishable {xs ys : MapData} (same : lookup k xs = lookup k ys)
    (op : WeakMapMethod) (recv value : Value) (h : Heap) :
    mapReply op recv value (Identity.language h k) (lookup k xs) =
      mapReply op recv value (Identity.language h k) (lookup k ys) := by rw [same]

theorem omitted_collection {xs : MapData} {ys : SetData}
    (map : Weak h xs) (set : Weak h ys)
    (removed : WeakProcessing.Targets) (miss : k ∉ removed)
    (m : WeakMapMethod) (s : WeakSetMethod) (recv payload : Value) :
    let x' := WeakProcessing.clearEntries removed xs
    let y' := WeakProcessing.clearEntries removed ys
    mapReply m recv payload (Identity.language h k) (lookup k x') =
      mapReply m recv payload (Identity.language h k) (lookup k xs) ∧
    setReply s recv (Identity.language h k) (has y' k) =
      setReply s recv (Identity.language h k) (has ys k) := by
  simp [has,map.lookup_sweep,set.lookup_sweep,miss]

end Ecma262.CollectionKeys.Methods
