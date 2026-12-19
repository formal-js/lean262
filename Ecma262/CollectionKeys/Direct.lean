module

public import Ecma262.CollectionKeys.Methods
public import Ecma262.CollectionKeys.Combine
public import Ecma262.Runtime.ClosureIterators

@[expose] public section

namespace Ecma262.CollectionKeys.Direct
open Collections Ecma262.Runtime Methods

variable {δ : Dispatch} {h f : Heap} {o : ObjectId} {c : Cell}
  {out : Outcome Value} {r : Realm} {xs : MapData} {ys : SetData}

theorem read_map (found : h.objects o = some c) (slot : c.mapData = some xs)
    {k : MapData → Program α} {result} :
    Runs δ h (Program.bind (mapEntries o) k) f result ↔ Runs δ h (k xs) f result := by
  simp only [mapEntries,Bind.bind,Program.bind_assoc,read_at found,slot]
  rfl

theorem write_map (found : h.objects o = some c)
    {k : Unit → Program α} {result} :
    Runs δ h (Program.bind (writeMap o xs) k) f result ↔
      Runs δ (h.set o {c with mapStorage := some (.load xs)}) (k ()) f result := by
  simp only [writeMap,Bind.bind,Program.bind_assoc,read_at found,write_at found]

theorem read_set (found : h.objects o = some c) (slot : c.setData = some ys)
    {k : SetData → Program α} {result} :
    Runs δ h (Program.bind (setEntries o) k) f result ↔ Runs δ h (k ys) f result := by
  simp only [setEntries,Bind.bind,Program.bind_assoc,read_at found,slot]
  rfl

theorem write_set (found : h.objects o = some c)
    {k : Unit → Program α} {result} :
    Runs δ h (Program.bind (writeSet o ys) k) f result ↔
      Runs δ (h.set o {c with setStorage := some (.load ys)}) (k ()) f result := by
  simp only [writeSet,Bind.bind,Program.bind_assoc,read_at found,write_at found]

/-- For an indexed lookup, absence is distinct from a present
undefined payload. -/
inductive MapCall where
  | clear | delete | get | getOrInsert | has | set | size

def MapCall.method : MapCall → MapMethod
  | .clear => .clear
  | .delete => .delete
  | .get => .get
  | .getOrInsert => .getOrInsert
  | .has => .has
  | .set => .set
  | .size => .size

inductive SetCall where
  | add | clear | delete | has | size

def SetCall.method : SetCall → SetMethod
  | .add => .add
  | .clear => .clear
  | .delete => .delete
  | .has => .has
  | .size => .size

abbrev Update (α : Type) := Value × Option (Entries α)

def MapCall.effect (o : ObjectId) (xs : MapData) (k v : Value) : MapCall → Update Value
  | .clear => (.undefined,some (Collections.clear xs))
  | .delete => (.boolean (Collections.has xs k),some (Collections.delete k xs).2)
  | .get => (mapGet xs k,none)
  | .getOrInsert => let pair := Collections.getOrInsert xs k v; (pair.1,some pair.2)
  | .has => (.boolean (Collections.has xs k),none)
  | .set => (.object o,some (put k v xs))
  | .size => (.number (sizeValue xs),none)

def SetCall.effect (o : ObjectId) (xs : SetData) (k : Value) : SetCall → Update Unit
  | .add => (.object o,some (setAdd xs k))
  | .clear => (.undefined,some (Collections.clear xs))
  | .delete => (.boolean (Collections.has xs k),some (Collections.delete k xs).2)
  | .has => (.boolean (Collections.has xs k),none)
  | .size => (.number (sizeValue xs),none)

def install (h : Heap) (o : ObjectId) (write : Entries α → Cell) : Option (Entries α) → Heap
  | some ys => h.set o (write ys)
  | none => h

theorem map_iff (found : h.objects o = some c) (slot : c.mapData = some xs)
    (op : MapCall) (args : List Value) :
    let effect := op.effect o xs (argument args 0) (argument args 1)
    Runs δ h (ClosureIterators.mapMethod r op.method (.object o) args) f out ↔
      f = install h o (fun data => {c with mapStorage := some (.load data)}) effect.2 ∧
        out = .ok effect.1 := by
  cases op <;> simp only [ClosureIterators.mapMethod,mapMethodWith,requireObject,
    MapCall.method,Bind.bind,done_bind,read_map found slot,write_map found,
    (delete_result xs (argument args 0)).1] <;> exact finish

theorem set_iff (found : h.objects o = some c) (slot : c.setData = some ys)
    (op : SetCall) (args : List Value) :
    let effect := op.effect o ys (argument args 0)
    Runs δ h (ClosureIterators.setMethod r op.method (.object o) args) f out ↔
      f = install h o (fun data => {c with setStorage := some (.load data)}) effect.2 ∧
        out = .ok effect.1 := by
  cases op <;> simp only [ClosureIterators.setMethod,setMethodWith,requireObject,
    SetCall.method,Bind.bind,done_bind,read_set found slot,write_set found,
    (delete_result ys (argument args 0)).1,set_has] <;> exact finish

theorem map_preserves (found : h.objects o = some c) (slot : c.mapData = some xs)
    (ok : Valid xs) (op : MapCall) (args : List Value)
    (run : Runs δ h (ClosureIterators.mapMethod r op.method (.object o) args) f out) :
    let effect := op.effect o xs (argument args 0) (argument args 1)
    ∃ d, f.objects o = some d ∧ d.mapData = some (effect.2.getD xs) ∧
      Valid (effect.2.getD xs) ∧ out = .ok effect.1 := by
  obtain ⟨rfl,output⟩ := (map_iff found slot op args).mp run
  intro effect
  have updated (u : Option MapData) :
      ∃ d, (install h o (fun data => {c with mapStorage := some (.load data)}) u).objects o = some d ∧
        d.mapData = some (u.getD xs) := by
    cases u with
    | none => exact ⟨_,found,slot⟩
    | some data => exact ⟨_,Heap.get_set ..,rfl⟩
  obtain ⟨d,live,data⟩ := updated effect.2
  refine ⟨d,live,data,?_,output⟩
  cases op <;> first | exact ok | exact valid_clear _ | exact ok.delete_key _ |
    exact ok.put_key _ _ | exact (ok.getOrInsert _ _).1

theorem set_preserves (found : h.objects o = some c) (slot : c.setData = some ys)
    (ok : Valid ys) (op : SetCall) (args : List Value)
    (run : Runs δ h (ClosureIterators.setMethod r op.method (.object o) args) f out) :
    let effect := op.effect o ys (argument args 0)
    ∃ d, f.objects o = some d ∧ d.setData = some (effect.2.getD ys) ∧
      Valid (effect.2.getD ys) ∧ out = .ok effect.1 := by
  obtain ⟨rfl,output⟩ := (set_iff found slot op args).mp run
  intro effect
  have updated (u : Option SetData) :
      ∃ d, (install h o (fun data => {c with setStorage := some (.load data)}) u).objects o = some d ∧
        d.setData = some (u.getD ys) := by
    cases u with
    | none => exact ⟨_,found,slot⟩
    | some data => exact ⟨_,Heap.get_set ..,rfl⟩
  obtain ⟨d,live,data⟩ := updated effect.2
  refine ⟨d,live,data,?_,output⟩
  cases op <;> first | exact ok | exact valid_clear _ | exact ok.delete_key _ | exact ok.add _

def compute (o : ObjectId) (key callback : Value) : Program Value := do
  let value ← call callback .undefined [canon key]
  let after ← mapEntries o
  writeMap o (put key value after)
  return value

theorem computed_iff (found : h.objects o = some c) (slot : c.mapData = some xs)
    (args : List Value) :
    let key := argument args 0
    let cb := argument args 1
    Runs δ h (ClosureIterators.mapMethod r .getOrInsertComputed (.object o) args) f out ↔
      Runs δ h (do
        unless ← isCallable cb do return ← .raise .typeError
        if let some present := lookup key xs then return present
        compute o key cb) f out := by
  intro key cb
  simp only [ClosureIterators.mapMethod,mapMethodWith,requireObject,Bind.bind,done_bind,
    read_map found slot]
  apply Iff.of_eq
  refine congrArg (fun p => Runs δ h p f out) ?_
  apply congrArg (Program.bind (isCallable cb))
  funext good
  cases good with
  | false => rfl
  | true =>
    simp only [getOrInsertComputed,↓reduceIte,Bool.not_true,Bool.false_eq_true]
    unfold cb key
    cases lookup (argument args 0) xs <;> rfl

theorem compute_iff (key cb : Value) :
    Runs δ h (compute o key cb) f out ↔
      (∃ m v d data, Runs δ h (call cb .undefined [canon key]) m (.ok v) ∧
        m.objects o = some d ∧ d.mapData = some data ∧
        f = m.set o {d with mapStorage := some (.load (put key v data))} ∧ out = .ok v) ∨
      (∃ m v d, Runs δ h (call cb .undefined [canon key]) m (.ok v) ∧
        m.objects o = some d ∧ d.mapData = none ∧ f = m ∧ out = .error (.fault .typeError)) ∨
      ∃ err, Runs δ h (call cb .undefined [canon key]) f (.error err) ∧ out = .error err := by
  rw [compute]
  simp only [Bind.bind]
  rw [Conventions.question_iff,←or_assoc]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨m,v,run,tail⟩
    rw [mapEntries] at tail
    simp only [Bind.bind,Program.bind_assoc] at tail
    cases tail with
    | step cmd rest =>
      obtain ⟨d,live,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases slot : d.mapData with
      | none =>
        simp only [Program.bind,slot] at rest
        cases rest
        exact .inr ⟨_,_,_,run,live,slot,rfl,rfl⟩
      | some data =>
        simp only [Program.bind,slot] at rest
        change Runs δ _ (Program.bind (writeMap o (put key v data)) (fun _ => .done v)) f out at rest
        rw [write_map live,Program.done,finish] at rest
        exact .inl ⟨_,_,_,_,run,live,slot,rest⟩
  · rintro (⟨m,v,d,data,run,live,slot,rfl,rfl⟩|⟨m,v,d,run,live,slot,rfl,rfl⟩)
    · refine ⟨m,v,run,?_⟩
      rw [read_map live slot,write_map live]
      exact .done
    · refine ⟨_,v,run,.step (.read live) ?_⟩
      simp only [Program.bind,slot]
      exact .done

end Ecma262.CollectionKeys.Direct
