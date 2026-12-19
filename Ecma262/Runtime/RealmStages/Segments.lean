module

public import Ecma262.Runtime.RealmStages.Tables

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open RealmLayout StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- A certificate can expose a result for use by subsequent commands.
In particular, the returned identity is shared even if other methods
are installed between its creation and its several property definitions. -/
structure Segment (r : Realm) (α : Type) where
  program : Program α
  search : State → Option (α × State)
  sound : ∀ (s t : State) (a : α), Clear s → search s = some (a,t) →
    Clear t ∧ Runs (stageDispatch r) s.heap program t.heap (.ok a)

namespace Segment
variable {r : Realm}

def done (a : α) : Segment r α where
  program := .done a
  search := fun s => some (a,s)
  sound := by intro s t b clear ok; cases ok; exact ⟨clear,.done⟩

def bind (q : Segment r α) (k : α → Segment r β) : Segment r β where
  program := Program.bind q.program fun a => (k a).program
  search := fun s => do
    let (a,t) ← q.search s
    (k a).search t
  sound := by
    intro s u b clear ok
    cases step : q.search s with
    | none => rw [step] at ok; contradiction
    | some pair =>
      obtain ⟨a,t⟩ := pair
      rw [step] at ok
      obtain ⟨middle,first⟩ := q.sound s t a clear step
      obtain ⟨last,rest⟩ := (k a).sound t u b middle ok
      exact ⟨last,Runs.bind_normal first rest⟩

instance : Monad (Segment r) where
  pure := done
  bind := bind

theorem bind_program (q : Segment r α) (k : α → Segment r β) :
    (q >>= k).program = Program.bind q.program (fun a => (k a).program) := rfl

def steps (r : Realm) (xs : List Step) : Segment r Unit where
  program := execute r xs
  search := fun s => (checkAll r s xs).map ((),·)
  sound := by
    intro s t a clear ok
    cases h : checkAll r s xs with
    | none => rw [h] at ok; contradiction
    | some v =>
      rw [h] at ok
      cases ok
      exact ⟨checkAll_clear _ _ _ _ clear h,checkAll_sound _ _ _ _ clear h⟩

theorem steps_program (r : Realm) (xs : List Step) : (steps r xs).program = execute r xs := rfl

def make (r : Realm) (op : Builtin) (n : Nat) (name : JSString) : Segment r ObjectId where
  program := createBuiltinFunction r op n (.str name)
  search := fun s =>
    let f : ObjectId := ⟨s.next⟩
    some (f,⟨initialized s.heap r f op r.functionProto n name name,s.next+1⟩)
  sound := by
    intro s t a clear ok
    cases ok
    exact ⟨clear.advance r op n name,
      unnamed_function r s.heap _ op r.functionProto n name (clear _ (Nat.le_refl _))⟩

theorem make_program (r : Realm) (op : Builtin) (n : Nat) (name : JSString) :
    (make r op n name).program = createBuiltinFunction r op n (.str name) := rfl

def readData (h : Heap) (o : ObjectId) (k : Key) : Option Value :=
  match h.objects o with
  | none => none
  | some c =>
    match c.flavor, c.typedArray, c.base.own k with
    | .ordinary, none, some ⟨.data v _,_,_⟩ | .array, none, some ⟨.data v _,_,_⟩ => some v
    | _, _, _ => none

theorem read_data_sound (r : Realm) (h : Heap) (o : ObjectId) (k : Key) (v : Value)
    (ok : readData h o k = some v) :
    Runs (stageDispatch r) h (get o k) h (.ok v) := by
  have live (c : Cell) (w enum cfg : Bool) (found : h.objects o = some c)
      (kind : c.flavor = .ordinary ∨ c.flavor = .array) (plain : c.typedArray = none)
      (own : c.base.own k = some ⟨.data v w,enum,cfg⟩) :
      Runs (stageDispatch r) h (get o k) h (.ok v) := by
    have read : Executes (stageDispatch r) h (.invoke o (.own k)) h
        (.ok (some ⟨.data v w,enum,cfg⟩)) := by
      refine .invoke found (body := .done (some ⟨.data v w,enum,cfg⟩)) ?_ .done
      rcases kind with eq|eq <;>
        simp [stageDispatch,ecmaDispatch,runtimeDispatch,eq,plain,objectDispatch,arrayBody,ordinaryBody,own]
    refine .step (.invoke found (body := ordinaryGet o k (.object o)) ?_ (.step read .done)) .done
    rcases kind with eq|eq <;>
      simp [stageDispatch,ecmaDispatch,runtimeDispatch,eq,plain,objectDispatch,arrayBody,ordinaryBody]
  unfold readData at ok
  split at ok
  · contradiction
  next c found =>
    split at ok
    · rename_i x w enum conf kind plain own
      cases ok
      exact live c _ _ _ found (.inl kind) plain own
    · rename_i x w enum conf kind plain own
      cases ok
      exact live c _ _ _ found (.inr kind) plain own
    · contradiction

def lookup (r : Realm) (o : ObjectId) (k : Key) : Segment r Value where
  program := get o k
  search := fun s => (readData s.heap o k).map (·,s)
  sound := by
    intro s t v clear ok
    cases e : readData s.heap o k with
    | none => rw [e] at ok; contradiction
    | some x =>
      rw [e] at ok
      cases ok
      exact ⟨clear,read_data_sound r _ _ _ _ e⟩

theorem lookup_program (r : Realm) (o : ObjectId) (k : Key) :
    (lookup r o k).program = get o k := rfl

end Segment

open Segment

def disposal (r : Realm) (mode : Bool) : Segment r Unit := do
  let ctor := r.disposableConstructor mode
  let proto := r.disposableProto mode
  let name := disposableName mode
  let op := fun m : DisposableMethod =>
    table proto [(m.name mode,m.arity,.disposable mode m)]
  steps r ([
    .allocate (.function ctor (.disposableCtor mode) r.functionProto 0 name),
    .allocate (.object proto {base := Ordinary.create (some r.objectProto)}),
    .put ctor (key "prototype") (.object proto) false false] ++
    op .adopt ++ [.put proto (key "constructor") (.object ctor)] ++
    op .«defer» ++ op .dispose ++
    [.accessor proto (.str (DisposableMethod.disposed.name mode)) (DisposableMethod.disposed.name mode)
      (.disposable mode .disposed)] ++
    op .move ++ op .use)
  let sym := if mode then r.asyncDisposeSymbol else r.disposeSymbol
  let dispose ← lookup r proto (.str (DisposableMethod.dispose.name mode))
  steps r [.put proto (.sym sym) dispose,.put proto (.sym r.tagSymbol) (.string name) false true]

theorem disposal_eq (r : Realm) (mode : Bool) :
    (disposal r mode).program = installDisposableStack r mode := by
  simp only [disposal,bind_program,steps_program,lookup_program,execute_append,execute_table,
    execute,Step.action,Entry.action,installDisposableStack,installTag,List.forIn_cons,
    List.forIn_nil,bind_eq,Program.bind_assoc,end_eq,pure_eq,reduceCtorEq,↓reduceIte]

def collection (r : Realm) (ctor proto : ObjectId) : List Step :=
  [.put ctor (key "prototype") (.object proto) false false,
   .accessor ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species,
   .put proto (key "constructor") (.object ctor)]

theorem collection_eq (r : Realm) (ctor proto : ObjectId) :
    execute r (collection r ctor proto) = installCollectionConstructor r ctor proto := by
  simp only [collection,execute,Step.action,installCollectionConstructor,bind_eq,end_eq]

def mapSegment (r : Realm) : Segment r Unit := do
  let p := r.mapProto
  steps r (table r.mapConstructor [(lit "groupBy",2,.mapGroupBy)] ++
    collection r r.mapConstructor p)
  let entries ← make r (.map (.iter .pair)) 0 (lit "entries")
  steps r (table p [(lit "clear",0,.map .clear),(lit "delete",1,.map .delete)] ++
    [.put p (key "entries") (.object entries)] ++
    table p [(lit "forEach",1,.map .forEach), (lit "get",1,.map .get),
      (lit "getOrInsert",2,.map .getOrInsert),
      (lit "getOrInsertComputed",2,.map .getOrInsertComputed),
      (lit "has",1,.map .has), (lit "keys",0,.map (.iter .key)), (lit "set",2,.map .set)] ++
    [.accessor p (key "size") (lit "size") (.map .size)] ++
    table p [(lit "values",0,.map (.iter .value))] ++
    [.put p (.sym r.iteratorSymbol) (.object entries),
     .put p (.sym r.tagSymbol) (.string (lit "Map")) false true] ++
    table r.mapIteratorProto [(lit "next",0,.mapNext)] ++
    [.put r.mapIteratorProto (.sym r.tagSymbol) (.string (lit "Map Iterator")) false true])

theorem map_eq (r : Realm) : (mapSegment r).program = installMap r := by
  simp only [mapSegment,bind_program,steps_program,make_program,execute_append,execute_table,
    collection_eq,execute,Step.action,installMap,installTag,bind_eq,Program.bind_assoc,end_eq]
  rfl

def setSegment (r : Realm) : Segment r Unit := do
  let p := r.setProto
  steps r (collection r r.setConstructor p)
  let values ← make r (.set (.iter false)) 0 (lit "values")
  steps r (table p [
    (lit "add",1,.set .add), (lit "clear",0,.set .clear), (lit "delete",1,.set .delete),
    (lit "difference",1,.set (.combine .difference)), (lit "entries",0,.set (.iter true)),
    (lit "forEach",1,.set .forEach), (lit "has",1,.set .has),
    (lit "intersection",1,.set (.combine .intersection)),
    (lit "isDisjointFrom",1,.set (.combine .disjoint)),
    (lit "isSubsetOf",1,.set (.combine .subset)),
    (lit "isSupersetOf",1,.set (.combine .superset))] ++
    [.put p (key "keys") (.object values),.accessor p (key "size") (lit "size") (.set .size)] ++
    table p [(lit "symmetricDifference",1,.set (.combine .symmetricDifference)),
      (lit "union",1,.set (.combine .union))] ++
    [.put p (key "values") (.object values),
     .put p (.sym r.iteratorSymbol) (.object values),
     .put p (.sym r.tagSymbol) (.string (lit "Set")) false true] ++
    table r.setIteratorProto [(lit "next",0,.setNext)] ++
    [.put r.setIteratorProto (.sym r.tagSymbol) (.string (lit "Set Iterator")) false true])

theorem set_eq (r : Realm) : (setSegment r).program = installSet r := by
  simp only [setSegment,bind_program,steps_program,make_program,execute_append,execute_table,
    collection_eq,execute,Step.action,installSet,installTag,bind_eq,Program.bind_assoc,end_eq]
  rfl

def collections (r : Realm) : Segment r Unit := do
  disposal r false
  disposal r true
  steps r (table r.forInIteratorProto [(lit "next",0,.forInNext)])
  mapSegment r
  setSegment r


theorem collection_factor (r : Realm) (ld : Bool) (extra : LegacyBuiltins) :
    afterWeak r ld extra =
      Program.bind (collections r).program (fun _ => afterCollections r ld extra) := by
  simp only [afterWeak,collections,bind_program,steps_program,disposal_eq,execute_table,map_eq,set_eq,
    bind_eq,Program.bind_assoc]

def alias (h : Heap) (o : ObjectId) (source dest : Key) : Bool :=
  match readData h o source,readData h o dest with
  | some (.object a),some (.object b) => decide (a = b)
  | _,_ => false

theorem alias_reads (r : Realm) (h : Heap) (o : ObjectId) (source dest : Key)
    (ok : alias h o source dest) :
    ∃ fn, Runs (stageDispatch r) h (get o source) h (.ok (.object fn)) ∧
      Runs (stageDispatch r) h (get o dest) h (.ok (.object fn)) := by
  unfold alias at ok
  split at ok
  next a b src dst =>
    have eq := of_decide_eq_true ok
    subst b
    exact ⟨_,read_data_sound _ _ _ _ _ src,read_data_sound _ _ _ _ _ dst⟩
  · contradiction

def aliases (r : Realm) (h : Heap) : Bool :=
  alias h (r.disposableProto false) (key "dispose") (.sym r.disposeSymbol) &&
  alias h (r.disposableProto true) (key "disposeAsync") (.sym r.asyncDisposeSymbol) &&
  alias h r.mapProto (key "entries") (.sym r.iteratorSymbol) &&
  alias h r.setProto (key "values") (.sym r.iteratorSymbol) &&
  alias h r.setProto (key "values") (key "keys")

def inspect (r : Realm) (s : State) (lp la wr : Bool) : Option (Nat × Nat × Bool) :=
  (checkAll r s (throughWeak r lp la wr)).bind fun middle =>
    ((collections r).search middle).map fun (_,last) => (middle.next,last.next,aliases r last.heap)

theorem inspect_sound (r : Realm) (s : State) (lp la wr : Bool) (start finish : Nat)
    (ok : inspect r s lp la wr = some (start,finish,true)) (clear : Clear s) :
    ∃ m t : State, m.next = start ∧ t.next = finish ∧ Clear m ∧ Clear t ∧ aliases r t.heap ∧
      Runs (stageDispatch r) s.heap (execute r (throughWeak r lp la wr)) m.heap (.ok ()) ∧
      Runs (stageDispatch r) m.heap (collections r).program t.heap (.ok ()) := by
  unfold inspect at ok
  cases checked : checkAll r s (throughWeak r lp la wr) with
  | none => rw [checked] at ok; contradiction
  | some m =>
    rw [checked] at ok
    change ((collections r).search m).map (fun (_,last) => (m.next,last.next,aliases r last.heap)) =
      some (start,finish,true) at ok
    have clear' := checkAll_clear _ _ _ _ clear checked
    cases result : (collections r).search m with
    | none => simp [result] at ok
    | some pair =>
      obtain ⟨u,t⟩ := pair
      simp only [result,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨free,run⟩ := (collections r).sound m t u clear' result
      exact ⟨m,t,ok.1,ok.2.1,clear',free,ok.2.2,checkAll_sound _ _ _ _ clear checked,run⟩

end Ecma262.Runtime.RealmStages
