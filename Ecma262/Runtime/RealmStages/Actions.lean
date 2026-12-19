module

public import Ecma262.Runtime.RealmStages.Segments

@[expose] public section

namespace Ecma262.Runtime.RealmStages.Segment

variable {r : Realm}
set_option maxRecDepth 8192

theorem pure_program (x : α) : (pure x : Segment r α).program = pure x := rfl

theorem ite_program (p : Prop) [Decidable p] (yes no : Segment r α) :
    (if p then yes else no).program = if p then yes.program else no.program := by
  split <;> rfl

theorem loop_program (xs : List α) (start : β) (f : α → β → Segment r (ForInStep β)) :
    (forIn xs start f).program = forIn xs start (fun a b => (f a b).program) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons,bind_program,bind_eq]
    congr 1
    funext a
    cases a with
    | done => rfl
    | yield b => exact ih b

def single (r : Realm) (action : Step) : Segment r Unit := steps r [action]

theorem single_program (r : Realm) (action : Step) : (single r action).program = action.action r := by
  rw [single,steps_program,execute,execute,end_eq]

def methods (r : Realm) (o : ObjectId) (xs : List MethodRow) :=
  steps r (table o xs)

theorem methods_program (r : Realm) (o : ObjectId) (xs : List MethodRow) :
    (methods r o xs).program = installMethods r o xs := by
  rw [methods,steps_program,execute_table]

def intrinsic (r : Realm) (o : ObjectId) (c : Cell) :=
  single r (.allocate (.object o c))

def named (r : Realm) (o : ObjectId) (op : Builtin) (proto : ObjectId) (n : Nat) (s : JSString) :=
  single r (.allocate (.function o op proto n s))

def put (r : Realm) (o : ObjectId) (k : Key) (v : Value) (w cfg : Bool := true) :=
  single r (.put o k v w cfg)

def accessor (r : Realm) (o : ObjectId) (k : Key) (name : JSString)
    (getter : Builtin) (setter : Option Builtin := none) :=
  single r (.accessor o k name getter setter)

def tag (r : Realm) (o : ObjectId) (s : JSString) :=
  put r o (.sym r.tagSymbol) (.string s) false true

def newObject (r : Realm) (proto : Option ObjectId) : Segment r ObjectId where
  program := ordinaryObjectCreate proto
  search := fun s => some (⟨s.next⟩,⟨s.heap.set ⟨s.next⟩ (ordinaryWithSlots proto []),s.next+1⟩)
  sound := by
    intro s t o clear ok
    cases ok
    refine ⟨?_,.step (.alloc (clear _ (Nat.le_refl _))) .done⟩
    intro j high
    change s.next + 1 ≤ j.id at high
    have ne : j ≠ ⟨s.next⟩ := by intro eq; rw [eq] at high; exact Nat.not_succ_le_self _ high
    exact (Heap.get_other _ _ _ _ ne).trans (clear _ (by omega))

def enumerated (r : Realm) (o : ObjectId) (k : Key) (v : Value) : Segment r Unit where
  program := createDataPropertyOrThrow o k v
  search := fun s =>
    match s.heap.objects o with
    | none => none
    | some c =>
      if c.base.extensible && c.typedArray.isNone && (c.base.own k).isNone then
        match c.flavor with
        | .ordinary => some ((),⟨s.heap.set o
            {c with base := c.base.put k ⟨.data v true,true,true⟩},s.next⟩)
        | _ => none
      else none
  sound := by
    intro s t u clear ok
    cases found : s.heap.objects o with
    | none => rw [found] at ok; contradiction
    | some c =>
      simp only [found] at ok
      split at ok
      next good =>
        obtain ⟨both,empty⟩ := Bool.and_eq_true_iff.mp good
        obtain ⟨ext,plain⟩ := Bool.and_eq_true_iff.mp both
        split at ok
        next kind =>
          cases ok
          let b := c.base.put k ⟨.data v true,true,true⟩
          refine ⟨clear.preserves _ _ _ found, .step (.invoke found
            (body := saveChange o c (true,b)) ?_ (.step (.write found) .done)) .done⟩
          simp only [stageDispatch,ecmaDispatch,runtimeDispatch,kind,Option.isNone_iff_eq_none.mp plain,
            objectDispatch,Option.isSome_none,Bool.false_eq_true,↓reduceIte,ordinaryBody,
            Ordinary.defineOwnProperty,Option.isNone_iff_eq_none.mp empty,Descriptor.validate,ext]
          rfl
        · contradiction
      · contradiction

theorem newObject_program (r : Realm) (proto : Option ObjectId) :
    (newObject r proto).program = ordinaryObjectCreate proto := rfl

theorem enumerated_program (r : Realm) (o : ObjectId) (k : Key) (v : Value) :
    (enumerated r o k v).program = createDataPropertyOrThrow o k v := rfl

end Ecma262.Runtime.RealmStages.Segment
