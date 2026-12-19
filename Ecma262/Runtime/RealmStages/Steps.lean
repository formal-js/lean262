module

public import Ecma262.Runtime.RealmStages.Targets

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open RealmLayout StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- A finite list of installation steps with an explicit source of
identities for anonymous functions. Acceptance is sufficient for an
actual execution. Rejection makes no claim about other possible runs. -/
structure State where
  heap : Heap
  next : Nat

inductive Step where
  | allocate (entry : Entry)
  | accessor (o : ObjectId) (k : Key) (name : JSString) (getter : Builtin) (setter : Option Builtin := none)
  | put (o : ObjectId) (k : Key) (v : Value) (w cfg : Bool := true)
  | method (o : ObjectId) (k : Key) (name : JSString) (n : Nat) (op : Builtin)
      (w cfg : Bool := true)

def Step.action (r : Realm) : Step → Program Unit
  | .allocate e => e.action r
  | .accessor o k name getter setter => installAccessor r o k name getter setter
  | .put o k v w cfg => installData o k v w cfg
  | .method o k name n op w cfg => do
    let f ← createBuiltinFunction r op n (.str name)
    installData o k (.object f) w cfg

def ordinaryTarget (c : Cell) : Bool :=
  c.base.extensible && match c.flavor with
    | .ordinary | .immutablePrototype => c.typedArray.isNone
    | .builtin _ => true
    | _ => false

theorem ordinary_target (c : Cell) (ok : ordinaryTarget c) : OrdinaryTarget c := by
  obtain ⟨ext,kind⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨ext,?_⟩
  cases eq : c.flavor <;> simp [eq] at kind
  · exact .inl ⟨.inl rfl,kind⟩
  · exact .inl ⟨.inr rfl,kind⟩
  · exact .inr ⟨_,rfl⟩

def State.write (s : State) (o : ObjectId) (k : Key) (v : Value) (w cfg : Bool) : Option State :=
  match s.heap.objects o with
  | none => none
  | some c =>
    if (ordinaryTarget c || extraTarget c k) && (c.base.own k).isNone
    then some ⟨s.heap.set o (data c k v w cfg),s.next⟩
    else none

def State.prefixed (r : Realm) (s : State) (op : Builtin) (n : Nat)
    (pre raw : JSString) : Option State :=
  let us := pre.val ++ [32] ++ raw.val
  if valid : us.length < 2^53 then
    some ⟨initialized s.heap r ⟨s.next⟩ op r.functionProto n ⟨us,valid⟩ ⟨us,valid⟩,s.next+1⟩
  else none

def accessorCell (c : Cell) (k : Key) (g : ObjectId) (setter : Option ObjectId) : Cell :=
  {c with base := c.base.put k ⟨.accessor (some g) setter,false,true⟩}

def State.setAccessor (s : State) (o : ObjectId) (k : Key) (g : ObjectId)
    (setter : Option ObjectId) : Option State :=
  match s.heap.objects o with
  | none => none
  | some c =>
    if ordinaryTarget c && (c.base.own k).isNone
    then some ⟨s.heap.set o (accessorCell c k g setter),s.next⟩
    else none

def State.accessor (r : Realm) (s : State) (o : ObjectId) (k : Key) (name : JSString)
    (getter : Builtin) (setter : Option Builtin) : Option State := do
  let t ← s.prefixed r getter 0 (lit "get") name
  match setter with
  | none => t.setAccessor o k ⟨s.next⟩ none
  | some code =>
    let u ← t.prefixed r code 1 (lit "set") name
    u.setAccessor o k ⟨s.next⟩ (some ⟨t.next⟩)

def check (r : Realm) (s : State) : Step → Option State
  | .allocate e =>
    if (s.heap.objects e.id).isNone && decide (e.id.id < s.next) then some ⟨e.writes r s.heap,s.next⟩ else none
  | .accessor o k name getter setter => s.accessor r o k name getter setter
  | .put o k v w cfg => s.write o k v w cfg
  | .method o k name n op w cfg =>
    let f : ObjectId := ⟨s.next⟩
    let h := initialized s.heap r f op r.functionProto n name name
    State.write ⟨h,s.next + 1⟩ o k (.object f) w cfg

theorem write_sound (r : Realm) (s t : State) (o : ObjectId) (k : Key) (v : Value)
    (w cfg : Bool) (ok : s.write o k v w cfg = some t) :
    Runs (stageDispatch r) s.heap (installData o k v w cfg) t.heap (.ok ()) := by
  unfold State.write at ok
  split at ok
  · contradiction
  next c found =>
    split at ok
    next yes =>
      obtain ⟨norm,free⟩ := Bool.and_eq_true_iff.mp yes
      cases ok
      rcases Bool.or_eq_true_iff.mp norm with normal | special
      · exact add_data _ _ _ _ _ _ _ _ found (ordinary_target _ normal) (Option.isNone_iff_eq_none.mp free)
      · exact extra_data _ _ _ _ _ _ _ _ found special (Option.isNone_iff_eq_none.mp free)
    · contradiction

/-- Only the end of the occupied address range matters for an
anonymous allocation. Prove this invariant once rather than expanding
every earlier heap write at each fresh address. -/
def Clear (s : State) : Prop :=
  ∀ j : ObjectId, s.next ≤ j.id → s.heap.objects j = none

theorem Clear.preserves {s : State} (clear : Clear s) (o : ObjectId) (c d : Cell)
    (found : s.heap.objects o = some c) : Clear ⟨s.heap.set o d,s.next⟩ := by
  intro j high
  have ne : j ≠ o := by
    intro eq
    subst j
    rw [clear _ high] at found
    contradiction
  exact (Heap.get_other _ _ _ _ ne).trans (clear _ high)

theorem Clear.advance {s : State} (clear : Clear s) (r : Realm) (op : Builtin)
    (n : Nat) (name : JSString) :
    Clear ⟨initialized s.heap r ⟨s.next⟩ op r.functionProto n name name,s.next+1⟩ := by
  intro j high
  change s.next + 1 ≤ j.id at high
  have ne : j ≠ ⟨s.next⟩ := by intro eq; rw [eq] at high; exact Nat.not_succ_le_self _ high
  simp only [initialized,Heap.get_other _ _ _ _ ne]
  exact clear _ (by omega)

theorem Clear.write {s t : State} (clear : Clear s) (o : ObjectId) (k : Key) (v : Value)
    (w cfg : Bool) (ok : s.write o k v w cfg = some t) : Clear t := by
  unfold State.write at ok
  split at ok
  · contradiction
  next c live =>
    split at ok
    · cases ok; exact clear.preserves _ _ _ live
    · contradiction

theorem Clear.accessorWrite {s t : State} (clear : Clear s) (o : ObjectId) (k : Key)
    (g : ObjectId) (setter : Option ObjectId) (ok : s.setAccessor o k g setter = some t) :
    Clear t := by
  unfold State.setAccessor at ok
  split at ok
  · contradiction
  next c live =>
    split at ok
    · cases ok; exact clear.preserves _ _ _ live
    · contradiction

theorem Clear.prefixed {s t : State} (clear : Clear s) (r : Realm) (op : Builtin)
    (n : Nat) (pre raw : JSString) (ok : s.prefixed r op n pre raw = some t) : Clear t := by
  simp only [State.prefixed] at ok
  split at ok
  · cases ok; exact clear.advance r op n _
  · contradiction

theorem Clear.accessor {s t : State} (clear : Clear s) (r : Realm) (o : ObjectId)
    (k : Key) (name : JSString) (g : Builtin) (setter : Option Builtin)
    (ok : s.accessor r o k name g setter = some t) : Clear t := by
  unfold State.accessor at ok
  cases get : s.prefixed r g 0 (lit "get") name with
  | none => rw [get] at ok; contradiction
  | some u =>
    rw [get] at ok
    have clear' := clear.prefixed _ _ _ _ _ get
    cases setter with
    | none => exact clear'.accessorWrite _ _ _ _ ok
    | some op =>
      change (u.prefixed r op 1 (lit "set") name).bind
        (fun v => v.setAccessor o k ⟨s.next⟩ (some ⟨u.next⟩)) = some t at ok
      cases set : u.prefixed r op 1 (lit "set") name with
      | none => rw [set] at ok; contradiction
      | some v =>
        rw [set] at ok
        exact (clear'.prefixed _ _ _ _ _ set).accessorWrite _ _ _ _ ok

theorem prefixed_sound (r : Realm) (s t : State) (op : Builtin) (n : Nat) (pre raw : JSString)
    (clear : Clear s) (ok : s.prefixed r op n pre raw = some t) :
    Runs (stageDispatch r) s.heap (createBuiltinFunction r op n (.str raw) (some pre))
      t.heap (.ok ⟨s.next⟩) := by
  simp only [State.prefixed] at ok
  split at ok
  next valid =>
    cases ok
    exact create_method r s.heap _ op r.functionProto n raw (some pre) ⟨_,valid⟩ rfl
      (clear _ (Nat.le_refl _))
  · contradiction

theorem set_accessor_sound (r : Realm) (s t : State) (o : ObjectId) (k : Key)
    (g : ObjectId) (setter : Option ObjectId) (ok : s.setAccessor o k g setter = some t) :
    Runs (stageDispatch r) s.heap
      (definePropertyOrThrow o k ⟨.accessor (some (some g)) (some setter),some false,some true⟩)
      t.heap (.ok ()) := by
  unfold State.setAccessor at ok
  split at ok
  · contradiction
  next c found =>
    split at ok
    next yes =>
      obtain ⟨norm,free⟩ := Bool.and_eq_true_iff.mp yes
      have empty := Option.isNone_iff_eq_none.mp free
      cases ok
      refine .step (.invoke found (body := saveChange o c (true,(accessorCell c k g setter).base))
        ?_ (.step (.write found) .done)) .done
      obtain ⟨ext,⟨flavor,plain⟩|⟨op,flavor⟩⟩ := ordinary_target c norm
      · cases flavor with
        | inl eq | inr eq =>
          simp only [stageDispatch,ecmaDispatch,runtimeDispatch,eq,plain,objectDispatch,
            Option.isSome_none,Bool.false_eq_true,↓reduceIte,immutableBody,ordinaryBody,
            Ordinary.defineOwnProperty,empty,Descriptor.validate,ext]
          rfl
      · simp only [stageDispatch,ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody,
          Ordinary.defineOwnProperty,empty,Descriptor.validate,ext]
        rfl
    · contradiction

theorem accessor_sound (r : Realm) (s t : State) (o : ObjectId) (k : Key) (name : JSString)
    (getter : Builtin) (setter : Option Builtin)
    (clear : Clear s) (ok : s.accessor r o k name getter setter = some t) :
    Runs (stageDispatch r) s.heap (installAccessor r o k name getter setter) t.heap (.ok ()) := by
  unfold State.accessor at ok
  cases get : s.prefixed r getter 0 (lit "get") name with
  | none => rw [get] at ok; contradiction
  | some g =>
    rw [get] at ok
    have got := prefixed_sound r s g _ _ _ _ clear get
    cases setter with
    | none =>
      exact Runs.bind_normal (k := fun f => definePropertyOrThrow o k
        ⟨.accessor (some (some f)) (some none),some false,some true⟩)
        got (set_accessor_sound r g t _ _ _ _ ok)
    | some op =>
      change (g.prefixed r op 1 (lit "set") name).bind
        (fun u => u.setAccessor o k ⟨s.next⟩ (some ⟨g.next⟩)) = some t at ok
      cases set : g.prefixed r op 1 (lit "set") name with
      | none => rw [set] at ok; contradiction
      | some u =>
        rw [set] at ok
        have made := prefixed_sound r g u _ _ _ _ (clear.prefixed _ _ _ _ _ get) set
        let attach := fun f z => definePropertyOrThrow o k
          ⟨.accessor (some (some f)) (some (some z)),some false,some true⟩
        have run := Runs.bind_normal (k := fun f =>
          Program.bind (createBuiltinFunction r op 1 (.str name) (some (lit "set"))) (attach f))
          got (Runs.bind_normal (k := attach ⟨s.next⟩) made (set_accessor_sound r u t _ _ _ _ ok))
        have map_eq (p : Program ObjectId) :
            (some <$> p) = Program.bind p (fun a => Program.done (some a)) := rfl
        have eq : installAccessor r o k name getter (some op) =
            Program.bind (createBuiltinFunction r getter 0 (.str name) (some (lit "get"))) (fun f =>
              Program.bind (createBuiltinFunction r op 1 (.str name) (some (lit "set"))) (attach f)) := by
          simp only [installAccessor,map_eq,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
            Program.bind_assoc]
          rfl
        rw [eq]
        exact run

theorem check_clear (r : Realm) (s t : State) (step : Step) (clear : Clear s)
    (ok : check r s step = some t) : Clear t := by
  cases step with
  | allocate e =>
    simp only [check] at ok
    split at ok
    next good =>
      have low : e.id.id < s.next := of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
      cases ok
      intro j high
      change s.next ≤ j.id at high
      have ne : j ≠ e.id := by intro eq; rw [eq] at high; omega
      exact (e.other _ _ ne).trans (clear _ high)
    · contradiction
  | accessor o k name g setter => exact clear.accessor _ _ _ _ _ _ ok
  | put o k v w cfg => exact clear.write _ _ _ _ _ ok
  | method o k name n op w cfg => exact (clear.advance r op n name).write _ _ _ _ _ ok

theorem check_sound (r : Realm) (s t : State) (step : Step) (clear : Clear s)
    (ok : check r s step = some t) :
    Runs (stageDispatch r) s.heap (step.action r) t.heap (.ok ()) := by
  cases step with
  | allocate e =>
    simp only [check] at ok
    split at ok
    next free =>
      cases ok
      exact e.success r s.heap (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp free).1)
    · contradiction
  | accessor o k name g setter => exact accessor_sound r s t o k name g setter clear ok
  | put o k v w cfg => exact write_sound _ _ _ _ _ _ _ _ ok
  | method o k name n op w cfg =>
    exact Runs.bind_normal (k := fun f => installData o k (.object f) w cfg)
      (unnamed_function r s.heap ⟨s.next⟩ op r.functionProto n name (clear _ (Nat.le_refl _)))
      (write_sound _ _ _ _ _ _ _ _ ok)

def execute (r : Realm) : List Step → Program Unit
  | [] => .done ()
  | x :: xs => Program.bind (x.action r) fun _ => execute r xs

def checkAll (r : Realm) (s : State) : List Step → Option State
  | [] => some s
  | x :: xs => (check r s x).bind fun t => checkAll r t xs

theorem checkAll_sound (r : Realm) (s t : State) (xs : List Step)
    (clear : Clear s) (ok : checkAll r s xs = some t) :
    Runs (stageDispatch r) s.heap (execute r xs) t.heap (.ok ()) := by
  induction xs generalizing s with
  | nil => cases ok; exact .done
  | cons x xs ih =>
    rw [checkAll] at ok
    cases e : check r s x with
    | none => rw [e] at ok; contradiction
    | some u =>
      rw [e] at ok
      exact Runs.bind_normal (k := fun _ => execute r xs) (check_sound r s u x clear e)
        (ih u (check_clear r s u x clear e) ok)

theorem checkAll_clear (r : Realm) (s t : State) (xs : List Step)
    (clear : Clear s) (ok : checkAll r s xs = some t) : Clear t := by
  induction xs generalizing s with
  | nil => cases ok; exact clear
  | cons x xs ih =>
    rw [checkAll] at ok
    cases e : check r s x with
    | none => rw [e] at ok; contradiction
    | some u =>
      rw [e] at ok
      exact ih u (check_clear r s u x clear e) ok

theorem checked (r : Realm) (s : State) (xs : List Step) (p : Program Unit)
    (eq : execute r xs = p) (clear : Clear s) (ok : (checkAll r s xs).isSome) :
    ∃ t, checkAll r s xs = some t ∧ Runs (stageDispatch r) s.heap p t.heap (.ok ()) := by
  obtain ⟨t,good⟩ := Option.isSome_iff_exists.mp ok
  subst p
  exact ⟨t,good,checkAll_sound r s t xs clear good⟩

def table (o : ObjectId) (ms : List MethodRow) : List Step :=
  ms.map fun (name,n,op) => .method o (.str name) name n op

theorem bind_eq (q : Program α) (k : α → Program β) : (q >>= k) = Program.bind q k := Ecma262.Runtime.RealmStages.bind_unit q k

theorem done_eq (a : α) (k : α → Program β) : Program.bind (Program.done a) k = k a := Program.done_bind a k

theorem pure_eq (a : α) (k : α → Program β) : Program.bind (pure a) k = k a := Program.pure_bind a k

theorem execute_table (r : Realm) (o : ObjectId) (ms : List MethodRow) :
    execute r (table o ms) = installMethods r o ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨name,n,op⟩ := m
    change Program.bind (Step.action r (.method o (.str name) name n op))
      (fun _ => execute r (table o ms)) = _
    rw [ih]
    simp only [installMethods,List.forIn_cons,Step.action,bind_eq,Program.bind_assoc,pure_eq]

theorem execute_append (r : Realm) (xs ys : List Step) :
    execute r (xs ++ ys) = Program.bind (execute r xs) (fun _ => execute r ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,execute,Program.bind_assoc,ih]

theorem finish (p : Program α) : Program.bind p Program.done = p := Program.bind_done p

theorem end_eq (p : Program Unit) : Program.bind p (fun _ => Program.done ()) = p := finish p

end Ecma262.Runtime.RealmStages
