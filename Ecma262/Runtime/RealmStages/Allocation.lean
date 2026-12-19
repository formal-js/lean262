module

public import Ecma262.Runtime.StableSort
public import Ecma262.Runtime.RealmLayout
public import Ecma262.Runtime.StandardObjects
public import Ecma262.Runtime.Laws
public import Ecma262.Runtime.FunctionExecution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RealmStages
open RealmLayout StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

/-- The same dispatch and host agent as Runner.initializeRealm. -/
def stageDispatch (r : Realm) := ecmaDispatch r {} {agentSignifier := r.agentSignifier} (some StableSort.policy)

theorem sorting (r : Realm) : SortDispatch.Admissible (stageDispatch r) StableSort.policy :=
  StableSort.admissible rfl

/-- Named allocation uses NewIntrinsic in place of AllocateObject. Both
variants perform the same observable writes to the function metadata. -/
private theorem metadata_writes (r : Realm) (h : Heap) (o : ObjectId) (op : Builtin)
    (parent : ObjectId) (len : Nat) (raw : JSString) (pre : Option JSString) (visible : JSString)
    (units : visible.val = (FunctionName.mk raw pre).units) :
    Runs (stageDispatch r) (h.set o (builtinCell r op (some parent)))
      (do setFunctionLength o (Number.ofInt len); setFunctionName o (.inl (.str raw)) pre)
      (initialized h r o op parent len visible visible) (.ok ()) := by
  let c := builtinCell r op (some parent)
  let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt len)))}
  let named := {lengthCell with initialName := some visible}
  let result := builtFunction r op parent len visible visible
  let h₁ := h.set o c
  let h₂ := h₁.set o lengthCell
  let h₃ := h₂.set o named
  have start : h₁.objects o = some c := h.get_set _ _
  have afterLength : h₂.objects o = some lengthCell := h₁.get_set _ _
  have afterName : h₃.objects o = some named := h₂.get_set _ _
  refine .step (.invoke start (body := saveChange o c (true,lengthCell.base))
    rfl (.step (.write start) .done)) ?_
  cases pre with
  | none =>
    have eq : visible = raw := Subtype.ext units
    subst visible
    refine .step (.read afterLength) (.step (.write afterLength) ?_)
    exact .step (.invoke afterName (body := saveChange o named (true,result.base))
      rfl (.step (.write afterName) .done)) .done
  | some pre =>
    obtain ⟨us,valid⟩ := visible
    change us = pre.val ++ [32] ++ raw.val at units
    subst us
    refine .step (.string valid) (.step (.read afterLength) (.step (.write afterLength) ?_))
    exact .step (.invoke afterName (body := saveChange o named (true,result.base))
      rfl (.step (.write afterName) .done)) .done

theorem named_function (r : Realm) (h : Heap) (o : ObjectId) (op : Builtin)
    (parent : ObjectId) (len : Nat) (name : JSString) (fresh : h.objects o = none) :
    Runs (stageDispatch r) h (installFunction r o op parent len name)
      (initialized h r o op parent len name name) (.ok ()) :=
  .step (.intrinsic fresh) (metadata_writes r h o op parent len name none name rfl)

theorem create_method (r : Realm) (h : Heap) (o : ObjectId) (op : Builtin)
    (parent : ObjectId) (len : Nat) (raw : JSString) (pre : Option JSString) (visible : JSString)
    (units : visible.val = (FunctionName.mk raw pre).units) (fresh : h.objects o = none) :
    Runs (stageDispatch r) h (createBuiltinFunction r op len (.str raw) pre (some (some parent)))
      (initialized h r o op parent len visible visible) (.ok o) := by
  refine .step (.alloc fresh) ?_
  have run := Runs.bind_normal (k := fun _ => Program.done o)
    (metadata_writes r h o op parent len raw pre visible units) (.done)
  simp only [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc] at run
  exact run

theorem unnamed_function (r : Realm) (h : Heap) (o : ObjectId) (op : Builtin)
    (parent : ObjectId) (len : Nat) (name : JSString) (fresh : h.objects o = none) :
    Runs (stageDispatch r) h (createBuiltinFunction r op len (.str name) none (some (some parent)))
      (initialized h r o op parent len name name) (.ok o) :=
  create_method r h o op parent len name none name rfl fresh

def thrower (r : Realm) : Cell :=
  builtFunction r .throwTypeError r.functionProto 0 JSString.empty JSString.empty

def closed (r : Realm) : Cell :=
  {thrower r with base := (thrower r).base.preventExtensions}

def lockedLength (r : Realm) : Cell :=
  {closed r with base := (closed r).base.put lengthKey (metadata (.number (.ofInt 0)) false)}

def frozen (r : Realm) : Cell :=
  {lockedLength r with base := (lockedLength r).base.put (key "name") (metadata (.string JSString.empty) false)}

def freezeWrites (r : Realm) (h : Heap) (o : ObjectId) : Heap :=
  ((h.set o (closed r)).set o (lockedLength r)).set o (frozen r)

/-- The only own keys are length and name, in that order. Run
SetIntegrityLevel through the concrete PreventExtensions, OwnPropertyKeys,
GetOwnProperty and DefineOwnProperty methods, preserving all heap effects. -/
theorem freeze (r : Realm) (h : Heap) (o : ObjectId) (found : h.objects o = some (thrower r)) :
    Runs (stageDispatch r) h (checkSuccess (setIntegrityLevel o .frozen))
      (freezeWrites r h o) (.ok ()) := by
  let h₁ := h.set o (closed r)
  let h₂ := h₁.set o (lockedLength r)
  have stopped : h₁.objects o = some (closed r) := h.get_set _ _
  have locked : h₂.objects o = some (lockedLength r) := h₁.get_set _ _
  refine .step (.invoke found (body := saveChange o (thrower r) (true,(closed r).base))
    rfl (.step (.write found) .done)) ?_
  have order : (closed r).base.ownPropertyKeys = [lengthKey,key "name"] := by
    have ord : (closed r).base.order = [lengthKey,key "name"] := rfl
    rw [Ordinary.ownPropertyKeys_of_no_index _ (by rw [ord]; decide +kernel),ord]
    decide +kernel
  refine .step (.invoke stopped (body := .done [lengthKey,key "name"]) ?_ .done) ?_
  · rw [← order]; rfl
  refine .step (.invoke stopped (body := .done (some (metadata (.number (.ofInt 0))))) rfl .done) ?_
  refine .step (.invoke stopped (body := saveChange o (closed r) (true,(lockedLength r).base))
    rfl (.step (.write stopped) .done)) ?_
  refine .step (.invoke locked (body := .done (some (metadata (.string JSString.empty)))) rfl .done) ?_
  exact .step (.invoke locked (body := saveChange o (lockedLength r) (true,(frozen r).base))
    rfl (.step (.write locked) .done)) .done

/-- One fresh identity, including any writes to that same identity
before the next allocation. No writes are collapsed, since Heap.set
tracks enumeration state as well as object contents. -/
inductive Entry where
  | object (id : ObjectId) (cell : Cell)
  | function (id : ObjectId) (op : Builtin) (parent : ObjectId) (len : Nat) (name : JSString)
  | restricted (id : ObjectId)

def Entry.id : Entry → ObjectId
  | .object o _ | .function o .. | .restricted o => o

def Entry.cell (r : Realm) : Entry → Cell
  | .object _ c => c
  | .function _ op parent n name => builtFunction r op parent n name name
  | .restricted _ => frozen r

def Entry.action (r : Realm) : Entry → Program Unit
  | .object o c => .issue (.newIntrinsic o c)
  | .function o op parent n name => installFunction r o op parent n name
  | .restricted o => do
    installFunction r o .throwTypeError r.functionProto 0 JSString.empty
    checkSuccess (setIntegrityLevel o .frozen)

def Entry.writes (r : Realm) (h : Heap) : Entry → Heap
  | .object o c => h.set o c
  | .function o op parent n name => initialized h r o op parent n name name
  | .restricted o => freezeWrites r (initialized h r o .throwTypeError r.functionProto 0
      JSString.empty JSString.empty) o

theorem Entry.success (r : Realm) (h : Heap) (e : Entry) (fresh : h.objects e.id = none) :
    Runs (stageDispatch r) h (e.action r) (e.writes r h) (.ok ()) := by
  cases e with
  | object => exact .step (.intrinsic fresh) .done
  | function => exact named_function _ _ _ _ _ _ _ fresh
  | restricted o =>
    refine Runs.bind_normal (k := fun _ => checkSuccess (setIntegrityLevel o .frozen))
      (named_function r h o .throwTypeError r.functionProto 0 JSString.empty fresh) ?_
    exact freeze _ _ _ (Heap.get_set _ _ _)

theorem Entry.at_id (r : Realm) (h : Heap) (e : Entry) :
    (e.writes r h).objects e.id = some (e.cell r) := by
  cases e <;> exact Heap.get_set _ _ _

theorem Entry.other (r : Realm) (h : Heap) (e : Entry) {j : ObjectId} (ne : j ≠ e.id) :
    (e.writes r h).objects j = h.objects j := by
  cases e <;> simp only [Entry.id] at ne <;>
    simp only [Entry.writes,initialized,freezeWrites,Heap.get_other _ _ _ _ ne]

def batch (r : Realm) : List Entry → Program Unit
  | [] => .done ()
  | e :: es => Program.bind (e.action r) fun _ => batch r es

def build (r : Realm) (h : Heap) : List Entry → Heap
  | [] => h
  | e :: es => build r (e.writes r h) es

def Ready (h : Heap) (es : List Entry) : Prop :=
  (es.map Entry.id).Nodup ∧ ∀ e ∈ es, h.objects e.id = none

theorem batch_success (r : Realm) (h : Heap) (es : List Entry) (ready : Ready h es) :
    Runs (stageDispatch r) h (batch r es) (build r h es) (.ok ()) := by
  induction es generalizing h with
  | nil => exact .done
  | cons e es ih =>
    obtain ⟨⟨apart,rest⟩,empty⟩ := And.intro (List.nodup_cons.mp ready.1) ready.2
    refine Runs.bind_normal (k := fun _ => batch r es) (e.success r h (empty _ (.head _)))
      (ih _ ⟨rest,?_⟩)
    intro a mem
    have ne : a.id ≠ e.id := fun eq => apart (List.mem_map.mpr ⟨a,mem,eq⟩)
    rw [Entry.other _ _ _ ne,empty _ (.tail _ mem)]

theorem outside (r : Realm) (h : Heap) (es : List Entry) {j : ObjectId}
    (absent : j ∉ es.map Entry.id) : (build r h es).objects j = h.objects j := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [build,ih _ absent.2,Entry.other _ _ _ absent.1]

theorem inside (r : Realm) (h : Heap) (es : List Entry) (unique : (es.map Entry.id).Nodup)
    (a : Entry) (mem : a ∈ es) : (build r h es).objects a.id = some (a.cell r) := by
  induction es generalizing h with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp unique
    rw [build]
    rcases List.mem_cons.mp mem with eq | later
    · subst e; rw [outside _ _ _ apart,Entry.at_id]
    · exact ih _ rest later

theorem symbols (r : Realm) (h : Heap) (es : List Entry) :
    (build r h es).wellKnown = h.wellKnown := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih => rw [build,ih]; cases e <;> rfl

def children (parent : ObjectId) (os : List ObjectId) : List Entry :=
  os.map fun o => .object o {base := Ordinary.create (some parent)}

def errors (r : Realm) (kind : ErrorKind) : List Entry :=
  let ctorParent := if kind == .base then r.functionProto else r.errorConstructor .base
  let parent := if kind == .base then r.objectProto else r.errorProto .base
  [.function (r.errorConstructor kind) (.errorCtor kind) ctorParent kind.arity kind.name,
   .object (r.errorProto kind) {base := Ordinary.create (some parent)}]

def initial (r : Realm) : List Entry :=
  [.object r.objectProto {base := Ordinary.create none, flavor := .immutablePrototype},
   .function r.functionProto .functionProto r.objectProto 0 JSString.empty,
   .restricted r.throwTypeError,
   .function r.objectConstructor .objectCtor r.functionProto 1 (lit "Object"),
   .function r.proxyConstructor .proxyCtor r.functionProto 2 (lit "Proxy"),
   .function r.mapConstructor .mapCtor r.functionProto 0 (lit "Map"),
   .function r.setConstructor .setCtor r.functionProto 0 (lit "Set")] ++
  children r.objectProto [r.iteratorProto,r.mapProto,r.setProto,r.reflectObject,r.jsonObject] ++
  children r.iteratorProto [r.mapIteratorProto,r.setIteratorProto,r.forInIteratorProto,
    r.arrayIteratorProto,r.stringIteratorProto,r.wrapForValidIteratorProto,r.iteratorHelperProto] ++
  errorKinds.flatMap (errors r)

def offsets : List Nat :=
  [116,118,64,46,50,42,56,115,113,114,53,41,43,57,30,4,60,75,40,
   23,103,25,104,51,105,52,106,63,108,66,109,71,110,1,102,61,107]

theorem ids (p : Policies) (base : Nat) :
    (initial (realm p base)).map Entry.id = offsets.map (fun n => ⟨base + n⟩) := rfl

theorem distinct (p : Policies) (base : Nat) : ((initial (realm p base)).map Entry.id).Nodup := by
  rw [ids]
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (R := (· ≠ ·))
    (fun ne eq => ne (Nat.add_left_cancel (ObjectId.mk.inj eq))) (by decide +kernel)

theorem ready (p : Policies) (base : Nat) (h : Heap)
    (empty : ∀ o : ObjectId, base < o.id → o.id < base + 129 → h.objects o = none) :
    Ready h (initial (realm p base)) := by
  refine ⟨distinct p base,?_⟩
  intro a mem
  have within := List.mem_map_of_mem (f := Entry.id) mem
  rw [ids] at within
  obtain ⟨n,m,eq⟩ := List.mem_map.mp within
  have range : ∀ n ∈ offsets, 0 < n ∧ n < 129 := by decide +kernel
  have bounds := range n m
  rw [← eq]
  apply empty <;> dsimp <;> omega


def registerKeys (r : Realm) : Program Unit := do
  for (_,s,desc) in wellKnownSymbols r do Program.issue (.wellKnown ⟨desc,s⟩)

def afterCollections (r : Realm) (legacyDate : Bool) (extra : LegacyBuiltins) : Program Unit := do
  installArray r
  installArrayBuffer r false
  installArrayBuffer r true
  installTypedArrays r
  installDataView r
  installAtomics r
  installRegExp r extra
  installString r extra
  installJSON r
  installFunction r r.evalFunction .eval r.functionProto 1 (lit "eval")
  for (name,len,op) in globalFunctions r.browser extra do
    installFunction r (r.globalFunction op) (.globalFn op) r.functionProto len name
  installBoolean r
  installSymbol r
  installNumber r
  installBigInt r
  installMath r
  installDate r (r.browser || legacyDate) extra
  addRestrictedFunctionProperties r.functionProto r

def afterWeak (r : Realm) (legacyDate : Bool) (extra : LegacyBuiltins) : Program Unit := do
  installDisposableStack r false
  installDisposableStack r true
  installMethods r r.forInIteratorProto [(lit "next",0,.forInNext)]
  installMap r
  installSet r
  afterCollections r legacyDate extra

/-- Suffix of CreateIntrinsics after installing the nine error families. -/
def afterErrors (r : Realm) (legacyProto legacyAccessors legacyDate : Bool) (extra : LegacyBuiltins)
    (weakRefConstructor : Bool) : Program Unit := do
  installFunctionMethods r
  installObject r legacyProto legacyAccessors
  installReflection r
  installIterator r
  installAsyncIterator r
  installGeneratorFamily r false
  installGeneratorFamily r true
  installPromise r
  for kind in WeakKind.all do installWeak r kind weakRefConstructor
  afterWeak r legacyDate extra

def populate (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) : Program Unit :=
  Program.bind (installErrors r) fun _ => afterErrors r lp la ld extra wr

theorem bind_unit (q : Program α) (k : α → Program β) :
    (q >>= k) = Program.bind q k := rfl


private theorem append (r : Realm) (xs ys : List Entry) (k : Unit → Program α) :
    Program.bind (batch r (xs ++ ys)) k =
      Program.bind (batch r xs) (fun _ => Program.bind (batch r ys) k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,batch,Program.bind_assoc,ih]

def createChildren (parent : ObjectId) (os : List ObjectId) : Program Unit := do
  for o in os do
    Program.issue (.newIntrinsic o {base := Ordinary.create (some parent)})

theorem child_loop (r : Realm) (parent : ObjectId) (os : List ObjectId) :
    batch r (children parent os) = createChildren parent os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    change Program.bind (Program.issue (.newIntrinsic o {base := Ordinary.create (some parent)}))
      (fun _ => batch r (children parent os)) = _
    rw [ih]
    simp only [createChildren,List.forIn_cons,bind_unit,Program.bind_assoc,Ecma262.Runtime.Program.pure_bind]

def createErrors (r : Realm) (kinds : List ErrorKind) : Program Unit := do
  for kind in kinds do
    let ctorParent := if kind == .base then r.functionProto else r.errorConstructor .base
    let parent := if kind == .base then r.objectProto else r.errorProto .base
    installFunction r (r.errorConstructor kind) (.errorCtor kind) ctorParent kind.arity kind.name
    Program.issue (.newIntrinsic (r.errorProto kind) {base := Ordinary.create (some parent)})

theorem error_loop (r : Realm) (ks : List ErrorKind) :
    batch r (ks.flatMap (errors r)) = createErrors r ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons,errors,List.cons_append,List.nil_append,batch,Entry.action] at ih ⊢
    rw [ih]
    simp only [createErrors,List.forIn_cons,bind_unit,Program.bind_assoc,Ecma262.Runtime.Program.pure_bind]

theorem factor (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    createCoreIntrinsics r lp la ld extra wr =
      Program.bind (registerKeys r) (fun _ =>
        Program.bind (batch r (initial r)) (fun _ => populate r lp la ld extra wr)) := by
  simp only [initial,append,child_loop,error_loop,batch,Entry.action,Program.bind_assoc,
    Ecma262.Runtime.Program.done_bind,bind_unit]
  simp only [createCoreIntrinsics,registerKeys,createChildren,populate,afterErrors,afterWeak,afterCollections,bind_unit,
    Program.bind_assoc,Ecma262.Runtime.Program.pure_bind]
  rfl

/-- Compose the actual allocation loop with any subsequent derivation.
The suffix may finish abruptly as well as normally. -/
theorem continue_core {p : Policies} {base : Nat} {h h₁ h₂ : Heap} {lp la ld wr : Bool}
    {extra : LegacyBuiltins} {out : Outcome Unit}
    (opening : Runs (stageDispatch (realm p base)) h (registerKeys (realm p base)) h₁ (.ok ()))
    (empty : ∀ o : ObjectId, base < o.id → o.id < base + 129 → h₁.objects o = none)
    (tail : Runs (stageDispatch (realm p base))
      (build (realm p base) h₁ (initial (realm p base)))
      (populate (realm p base) lp la ld extra wr) h₂ out) :
    Runs (stageDispatch (realm p base)) h
      (createCoreIntrinsics (realm p base) lp la ld extra wr) h₂ out := by
  rw [factor]
  exact Runs.bind_normal opening (Runs.bind_normal
    (batch_success _ _ _ (ready p base h₁ empty)) tail)

end Ecma262.Runtime.RealmStages
