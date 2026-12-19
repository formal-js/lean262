module

public import Ecma262.Runtime.RealmStages.Steps

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open RealmLayout

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def functionSteps (r : Realm) : List Step :=
  let p := r.functionProto
  let ctor := r.asyncFunctionConstructor
  let proto := r.asyncFunctionProto
  [.allocate (.function r.functionConstructor .functionCtor p 1 (lit "Function")),
   .put r.functionConstructor (key "prototype") (.object p) false false] ++
  table p [(lit "apply",2,.functionApply),(lit "bind",1,.functionBind),
    (lit "call",1,.functionCall)] ++
  [.put p (key "constructor") (.object r.functionConstructor)] ++
  table p [(lit "toString",0,.functionString)] ++
  [.method p (.sym r.hasInstanceSymbol) (lit "[Symbol.hasInstance]") 1 .functionHasInstance false false,
   .allocate (.function ctor .asyncFunctionCtor r.functionConstructor 1 (lit "AsyncFunction")),
   .allocate (.object proto {base := Ordinary.create (some p)}),
   .put ctor (key "prototype") (.object proto) false false,
   .put proto (key "constructor") (.object ctor) false true,
   .put proto (.sym r.tagSymbol) (.string (lit "AsyncFunction")) false true]

theorem function_eq (r : Realm) : execute r (functionSteps r) = installFunctionMethods r := by
  simp only [functionSteps,execute_append,execute_table,execute,Step.action,Entry.action,
    installFunctionMethods,installTag,bind_eq,Program.bind_assoc,end_eq]
  rfl

def fromErrors (r : Realm) (h : Heap) (i : Nat) : State :=
  ⟨throughErrors r h i,i+2⟩

def objectSteps (r : Realm) (legacyProto legacyAccessors : Bool) : List Step :=
  let p := r.objectProto
  let ctor := r.objectConstructor
  [.put ctor (key "prototype") (.object p) false false] ++
  table ctor [
    (lit "assign",2,.objectStatic .assign), (lit "create",2,.objectStatic .create),
    (lit "defineProperties",2,.objectStatic .defineProperties),
    (lit "defineProperty",3,.objectStatic .defineProperty),
    (lit "entries",1,.objectStatic .entries), (lit "freeze",1,.objectStatic .freeze),
    (lit "fromEntries",1,.objectStatic .fromEntries),
    (lit "getOwnPropertyDescriptor",2,.objectStatic .getOwnPropertyDescriptor),
    (lit "getOwnPropertyDescriptors",1,.objectStatic .getOwnPropertyDescriptors),
    (lit "getOwnPropertyNames",1,.objectStatic .getOwnPropertyNames),
    (lit "getOwnPropertySymbols",1,.objectStatic .getOwnPropertySymbols),
    (lit "getPrototypeOf",1,.objectStatic .getPrototypeOf),
    (lit "groupBy",2,.objectStatic .groupBy), (lit "hasOwn",2,.objectStatic .hasOwn),
    (lit "is",2,.objectStatic .is), (lit "isExtensible",1,.objectStatic .isExtensible),
    (lit "isFrozen",1,.objectStatic .isFrozen), (lit "isSealed",1,.objectStatic .isSealed),
    (lit "keys",1,.objectStatic .keys), (lit "preventExtensions",1,.objectStatic .preventExtensions),
    (lit "seal",1,.objectStatic .seal), (lit "setPrototypeOf",2,.objectStatic .setPrototypeOf),
    (lit "values",1,.objectStatic .values)] ++
  [.put p (key "constructor") (.object ctor)] ++
  table p [
    (lit "hasOwnProperty",1,.objectProto .hasOwnProperty),
    (lit "isPrototypeOf",1,.objectProto .isPrototypeOf),
    (lit "propertyIsEnumerable",1,.objectProto .propertyIsEnumerable),
    (lit "toLocaleString",0,.objectProto .toLocaleString)] ++
  [.allocate (.function r.objectToString (.objectProto .toString) r.functionProto 0 (lit "toString")),
   .put p toStringKey (.object r.objectToString)] ++
  table p [(lit "valueOf",0,.objectProto .valueOf)] ++
  (if legacyProto then [.accessor p (key "__proto__") (lit "__proto__")
    (.objectProto .getProto) (some (.objectProto .setProto))] else []) ++
  (if legacyAccessors then table p [(lit "__defineGetter__",2,.objectProto .defineGetter),
      (lit "__defineSetter__",2,.objectProto .defineSetter),
      (lit "__lookupGetter__",1,.objectProto .lookupGetter),
      (lit "__lookupSetter__",1,.objectProto .lookupSetter)] else [])

theorem object_eq (r : Realm) (lp la : Bool) :
    execute r (objectSteps r lp la) = installObject r lp la := by
  cases lp <;> cases la <;>
    simp only [objectSteps,execute_append,execute_table,execute,Step.action,Entry.action,
      installObject,bind_eq,Program.bind_assoc,end_eq,Bool.false_eq_true,↓reduceIte, show (pure () : Program Unit) = Program.done () from rfl]

def reflectionSteps (r : Realm) : List Step :=
  table r.reflectObject [
    (lit "apply",3,.reflect .apply), (lit "construct",2,.reflect .construct),
    (lit "defineProperty",3,.reflect .defineProperty),
    (lit "deleteProperty",2,.reflect .deleteProperty), (lit "get",2,.reflect .get),
    (lit "getOwnPropertyDescriptor",2,.reflect .getOwnPropertyDescriptor),
    (lit "getPrototypeOf",1,.reflect .getPrototypeOf), (lit "has",2,.reflect .has),
    (lit "isExtensible",1,.reflect .isExtensible), (lit "ownKeys",1,.reflect .ownKeys),
    (lit "preventExtensions",1,.reflect .preventExtensions), (lit "set",3,.reflect .set),
    (lit "setPrototypeOf",2,.reflect .setPrototypeOf)] ++
  [.put r.reflectObject (.sym r.tagSymbol) (.string (lit "Reflect")) false true] ++
  table r.proxyConstructor [(lit "revocable",2,.proxyRevocable)]

theorem reflection_eq (r : Realm) : execute r (reflectionSteps r) = installReflection r := by
  simp only [reflectionSteps,execute_append,execute_table,execute,Step.action,
    installReflection,installTag,bind_eq,Program.bind_assoc,end_eq]

def iteratorRows : List MethodRow :=
  let lazyMethods := iteratorLazyMethods.map fun (s,len,m) => (s,len,Builtin.iteratorLazy m)
  let eagerMethods := iteratorEagerMethods.map fun (s,len,m) => (s,len,Builtin.iteratorEager m)
  (lazyMethods ++ eagerMethods).mergeSort fun x y => decide (x.1.val ≤ y.1.val)

def iteratorSteps (r : Realm) (rows : List MethodRow) : List Step :=
  let ctor := r.iteratorConstructor
  let proto := r.iteratorProto
  [.allocate (.function ctor .iteratorCtor r.functionProto 0 (lit "Iterator"))] ++
  table ctor [(lit "concat",0,.iteratorLazy .concat),(lit "from",1,.iteratorEager .fromSource)] ++
  [.put ctor (key "prototype") (.object proto) false false] ++
  table ctor [(lit "zip",1,.iteratorZip false),(lit "zipKeyed",1,.iteratorZip true)] ++
  table r.wrapForValidIteratorProto
    [(lit "next",0,.iteratorEager .wrapNext),(lit "return",0,.iteratorEager .wrapReturn)] ++
  table r.iteratorHelperProto [(lit "next",0,.helperNext),(lit "return",0,.helperReturn)] ++
  [.put r.iteratorHelperProto (.sym r.tagSymbol) (.string (lit "Iterator Helper")) false true] ++
  (rows.flatMap fun m => table proto [m] ++
    if m.1 = lit "chunks" then [.accessor proto (key "constructor") (lit "constructor")
      (.iteratorEager .getConstructor) (some (.iteratorEager .setConstructor))] else []) ++
  [.method proto (.sym r.disposeSymbol) (lit "[Symbol.dispose]") 0 (.iteratorEager .dispose),
   .method proto (.sym r.iteratorSymbol) (lit "[Symbol.iterator]") 0 .iteratorIdentity,
   .accessor proto (.sym r.tagSymbol) (lit "[Symbol.toStringTag]")
      (.iteratorEager .getTag) (some (.iteratorEager .setTag))]

def iteratorLoop (r : Realm) (proto : ObjectId) (rows : List MethodRow) : Program Unit := do
  for (name,len,op) in rows do
    installMethods r proto [(name,len,op)]
    if name = lit "chunks" then
      installAccessor r proto (key "constructor") (lit "constructor")
        (.iteratorEager .getConstructor) (some (.iteratorEager .setConstructor))

theorem iterator_loop (r : Realm) (proto : ObjectId) (rows : List MethodRow) :
    execute r (rows.flatMap fun m => table proto [m] ++
      if m.1 = lit "chunks" then [.accessor proto (key "constructor") (lit "constructor")
        (.iteratorEager .getConstructor) (some (.iteratorEager .setConstructor))] else []) =
      iteratorLoop r proto rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨name,n,op⟩ := row
    by_cases test : name = lit "chunks" <;>
      simp only [List.flatMap_cons,execute_append,execute_table,ih,test,↓reduceIte,execute,Step.action,
        iteratorLoop,List.forIn_cons,bind_eq,Program.bind_assoc,pure_eq,end_eq]

theorem iterator_eq (r : Realm) : execute r (iteratorSteps r iteratorRows) = installIterator r := by
  simp only [iteratorSteps,execute_append,execute_table,iterator_loop,execute,Step.action,Entry.action,
    installIterator,installTag,bind_eq,Program.bind_assoc,end_eq,iteratorLoop,pure_eq]
  rfl

def asyncIterSteps (r : Realm) : List Step :=
  let proto := r.asyncIteratorProto
  [.allocate (.object proto {base := Ordinary.create (some r.objectProto)}),
   .method proto (.sym r.asyncDisposeSymbol) (lit "[Symbol.asyncDispose]") 0 (.asyncIterator .dispose),
   .method proto (.sym r.asyncIteratorSymbol) (lit "[Symbol.asyncIterator]") 0 (.asyncIterator .identity),
   .allocate (.object r.asyncFromSyncIteratorProto {base := Ordinary.create (some proto)})] ++
  table r.asyncFromSyncIteratorProto [(lit "next",0,.asyncIterator .next),
    (lit "return",0,.asyncIterator .returnValue),(lit "throw",0,.asyncIterator .throwValue)]

theorem async_iter_eq (r : Realm) : execute r (asyncIterSteps r) = installAsyncIterator r := by
  simp only [asyncIterSteps,execute_append,execute_table,execute,Step.action,Entry.action,
    installAsyncIterator,bind_eq,Program.bind_assoc,end_eq]
  rfl

def generatorSteps (r : Realm) (mode : Bool) : List Step :=
  let name := if mode then lit "AsyncGeneratorFunction" else lit "GeneratorFunction"
  let tag := if mode then lit "AsyncGenerator" else lit "Generator"
  let ctor := r.generatorFunctionConstructor mode
  let fnProto := r.generatorFunctionProto mode
  let proto := r.generatorProto mode
  let parent := if mode then r.asyncIteratorProto else r.iteratorProto
  [.allocate (.function ctor (.generatorFunctionCtor mode) r.functionConstructor 1 name),
   .allocate (.object fnProto {base := Ordinary.create (some r.functionProto)}),
   .allocate (.object proto {base := Ordinary.create (some parent)}),
   .put ctor (key "prototype") (.object fnProto) false false,
   .put fnProto (key "constructor") (.object ctor) false true,
   .put fnProto (key "prototype") (.object proto) false true,
   .put fnProto (.sym r.tagSymbol) (.string name) false true,
   .put proto (key "constructor") (.object fnProto) false true] ++
  (if mode then table proto [(lit "next",1,.generatorMethod true .next)] else
    [.allocate (.function r.generatorNext (.generatorMethod false .next) r.functionProto 1 (lit "next")),
     .put proto (key "next") (.object r.generatorNext)]) ++
  table proto [(lit "return",1,.generatorMethod mode .returnValue),
    (lit "throw",1,.generatorMethod mode .throwValue)] ++
  [.put proto (.sym r.tagSymbol) (.string tag) false true]

theorem generator_eq (r : Realm) (mode : Bool) :
    execute r (generatorSteps r mode) = installGeneratorFamily r mode := by
  cases mode <;>
    simp only [generatorSteps,execute_append,execute_table,execute,Step.action,Entry.action,
      installGeneratorFamily,installTag,bind_eq,Program.bind_assoc,end_eq,Bool.false_eq_true,↓reduceIte]

def throughGenerators (r : Realm) (lp la : Bool) : List Step :=
  functionSteps r ++ objectSteps r lp la ++ reflectionSteps r ++ iteratorSteps r iteratorRows ++
    asyncIterSteps r ++ generatorSteps r false ++ generatorSteps r true

/-- A permutation certificate for the runtime's comparison sort. Both
lexicographic order and distinctness of names are checked on the real
method entries. This bypasses no comparisons in the program equality. -/
def rowAt (i : Fin 15) : MethodRow :=
  let lazyMethods := iteratorLazyMethods.map fun (s,len,m) => (s,len,Builtin.iteratorLazy m)
  let eagerMethods := iteratorEagerMethods.map fun (s,len,m) => (s,len,Builtin.iteratorEager m)
  (lazyMethods ++ eagerMethods)[i.val]'i.isLt

def order : List (Fin 15) := [0,1,7,2,8,3,9,10,11,4,12,13,5,14,6]

theorem sorted_rows : iteratorRows = order.map rowAt := by
  let cmp : Fin 15 → Fin 15 → Bool := fun i j => decide ((rowAt i).1.val ≤ (rowAt j).1.val)
  let src := List.finRange 15
  have perm : order.Perm src := by decide +kernel
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total _ _
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c
    simp only [cmp,decide_eq_true_eq]
    exact List.le_trans
  have sort : src.mergeSort cmp = order := by
    have left := List.mergeSort_perm src cmp
    refine List.Perm.eq_of_pairwise ?_ (List.pairwise_mergeSort trans total src)
      ?_ (left.trans perm.symm)
    · intro i j mi mj
      have unique : ∀ i ∈ order, ∀ j ∈ order, cmp i j = true → cmp j i = true → i = j := by
        decide +kernel
      exact unique i ((left.trans perm.symm).mem_iff.mp mi) j mj
    · decide +kernel
  rw [← sort,List.map_mergeSort (s := fun a b : MethodRow => decide (a.1.val ≤ b.1.val))
    (fun _ _ _ _ => rfl)]
  rfl

def series (o : ObjectId) (op : α → Builtin) (after : α → List Step)
    (ms : List (JSString × Nat × α)) : List Step :=
  ms.flatMap fun (s,n,m) => table o [(s,n,op m)] ++ after m

def seriesLoop (r : Realm) (o : ObjectId) (op : α → Builtin) (after : α → Program Unit)
    (ms : List (JSString × Nat × α)) : Program Unit := do
  for (s,n,m) in ms do
    installMethods r o [(s,n,op m)]
    after m

theorem series_eq (r : Realm) (o : ObjectId) (op : α → Builtin)
    (after : α → List Step) (tail : α → Program Unit) (ms : List (JSString × Nat × α))
    (eq : ∀ m, execute r (after m) = tail m) :
    execute r (series o op after ms) = seriesLoop r o op tail ms := by
  induction ms with
  | nil => rfl
  | cons row ms ih =>
    obtain ⟨s,n,m⟩ := row
    unfold series at ih ⊢
    simp only [List.flatMap_cons,execute_append,execute_table,ih,eq,seriesLoop,
      List.forIn_cons,bind_eq,Program.bind_assoc,pure_eq]

def promiseSteps (r : Realm) : List Step :=
  let ctor := r.promiseConstructor
  let proto := r.promiseProto
  [.allocate (.function ctor .promiseCtor r.functionProto 1 (lit "Promise")),
   .allocate (.object proto {base := Ordinary.create (some r.objectProto)})] ++
  table ctor [(lit "all",1,.promiseCombine .all),
    (lit "allSettled",1,.promiseCombine .allSettled),(lit "any",1,.promiseCombine .any)] ++
  [.put ctor (key "prototype") (.object proto) false false] ++
  table ctor [(lit "race",1,.promiseCombine .race)] ++
  series ctor .promiseMethod (fun _ => []) promiseStaticMethods ++
  [.accessor ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species] ++
  series proto .promiseMethod (fun m => if m = .catchError then
    [.put proto (key "constructor") (.object ctor)] else []) promiseProtoMethods ++
  [.put proto (.sym r.tagSymbol) (.string (lit "Promise")) false true]

theorem put_when (r : Realm) (cond : Prop) [Decidable cond] (o : ObjectId)
    (k : Key) (v : Value) :
    execute r (if cond then [.put o k v] else []) = (if cond then installData o k v else pure ()) := by
  split
  · simp only [execute,Step.action,end_eq]
  · rfl

theorem if_bind (cond : Prop) [Decidable cond] (x y : Program α) (k : α → Program β) :
    Program.bind (if cond then x else y) k =
      (if cond then Program.bind x k else Program.bind y k) := Program.if_bind cond x y k

theorem promise_eq (r : Realm) : execute r (promiseSteps r) = installPromise r := by
  have statics := series_eq r r.promiseConstructor Builtin.promiseMethod
    (fun _ => []) (fun _ => pure ()) promiseStaticMethods (fun _ => rfl)
  have methods := series_eq r r.promiseProto Builtin.promiseMethod _ _ promiseProtoMethods
    (fun m => put_when r (m = .catchError) r.promiseProto (key "constructor") (.object r.promiseConstructor))
  simp only [promiseSteps,execute_append,execute_table,statics,methods,execute,Step.action,Entry.action,
    installPromise,installTag,bind_eq,Program.bind_assoc,end_eq,seriesLoop,if_bind,pure_eq]

def weakSteps (r : Realm) (kind : WeakKind) (includeRef : Bool) : List Step :=
  let ctor := r.weakConstructor kind
  let proto := r.weakProto kind
  [.allocate (.function ctor (.weakCtor kind) r.functionProto kind.arity kind.name),
   .allocate (.object proto {base := Ordinary.create (some r.objectProto)}),
   .put ctor (key "prototype") (.object proto) false false] ++
  (if kind != .set && weakConstructorPresent r.browser includeRef kind then
    [.put proto (key "constructor") (.object ctor)] else []) ++
  series proto .weak (fun m => if m = .set .add then
    [.put proto (key "constructor") (.object ctor)] else []) (weakMethods kind) ++
  [.put proto (.sym r.tagSymbol) (.string kind.name) false true]

theorem weak_eq (r : Realm) (kind : WeakKind) (wr : Bool) :
    execute r (weakSteps r kind wr) = installWeak r kind wr := by
  have methods := series_eq r (r.weakProto kind) Builtin.weak _ _ (weakMethods kind)
    (fun m => put_when r (m = .set .add) (r.weakProto kind) (key "constructor")
      (.object (r.weakConstructor kind)))
  simp only [weakSteps,execute_append,methods,execute,Step.action,Entry.action,put_when,
    installWeak,installTag,bind_eq,Program.bind_assoc,end_eq,seriesLoop,if_bind,pure_eq]

def throughWeak (r : Realm) (lp la wr : Bool) : List Step :=
  throughGenerators r lp la ++ promiseSteps r ++ WeakKind.all.flatMap (fun k => weakSteps r k wr)

theorem tables_factor (r : Realm) (lp la ld : Bool) (extra : LegacyBuiltins) (wr : Bool) :
    afterErrors r lp la ld extra wr =
      Program.bind (execute r (throughWeak r lp la wr)) (fun _ => afterWeak r ld extra) := by
  simp only [afterErrors,throughWeak,throughGenerators,WeakKind.all,List.flatMap_cons,List.flatMap_nil,
    execute_append,execute,function_eq,object_eq,reflection_eq,iterator_eq,async_iter_eq,generator_eq,
    promise_eq,weak_eq,List.forIn_cons,List.forIn_nil,bind_eq,Program.bind_assoc,pure_eq,done_eq]

end Ecma262.Runtime.RealmStages
