module

public import Ecma262.IndexProof
public import Ecma262.Runtime.Invariants
public import Ecma262.Runtime.Conventions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringInstances
open Invariants

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {s : JSString} {o : ObjectId} {c : Cell} {h h' : Heap} {δ : Dispatch}

/-- Properties of String Instances. The length counts code *units*. -/
def lengthProperty (s : JSString) : Property :=
  ⟨.data (.number (Number.ofInt s.val.length)) false,false,false⟩

def initial (s : JSString) (proto : Option ObjectId) : Cell :=
  {base := (Ordinary.create proto).put lengthKey (lengthProperty s),flavor := .string s}

/-- The data descriptor for each code unit is virtual. Indexed names
must therefore be disjoint from the ordinary own-property store. -/
structure Shape (s : JSString) (c : Cell) : Prop where
  stringData : c.flavor = .string s
  ordinarySlots : c.typedArray = none
  callable : c.callable = false
  constructor : c.constructor = false
  length : c.base.own lengthKey = some (lengthProperty s)
  virtual : ∀ i, c.base.own (unitName s i) = none

theorem unit_index (choice : NumericText.Choice) (i : Fin s.val.length) :
    Index.IntegerIndex choice (unitName s i) i.val :=
  (Index.integer_iff _ _ _).mpr ⟨⟨_,rfl,rfl⟩,Nat.lt_trans i.isLt s.property⟩

theorem unit_injective (i j : Fin s.val.length) (eq : unitName s i = unitName s j) :
    i = j := by
  have index := unit_index (s := s) (fun _ _ => false) i
  rw [eq] at index
  exact Fin.ext (Index.integer_unique_value index (unit_index (fun _ _ => false) j))

theorem length_not_index (i : Fin s.val.length) : unitName s i ≠ lengthKey := by
  intro eq
  have spelled := ((Index.integer_iff _ _ _).mp
    (unit_index (s := s) (fun _ _ => false) i)).1
  rw [eq] at spelled
  obtain ⟨t,eq',digits⟩ := spelled
  have name : t = lit "length" := (Key.str.inj eq').symm
  rw [name] at digits
  have valid := (Index.digit_facts _ _ (NumberFormat.spells_digits i.val)).1
  rw [← digits] at valid
  have := valid 108 (by decide)
  omega

theorem shape_initial (s : JSString) (proto : Option ObjectId) : Shape s (initial s proto) := by
  refine ⟨rfl,rfl,rfl,rfl,by simp [initial,Ordinary.put],?_⟩
  intro i
  simp [initial,Ordinary.put,Ordinary.create,length_not_index]

theorem create (δ : Dispatch) (s : JSString) (proto : Option ObjectId)
    (fresh : h.objects o = none) :
    Runs δ h (stringCreate s proto) (h.set o (initial s proto)) (.ok o) :=
  .step (.alloc fresh) .done

theorem boxed (δ : Dispatch) (r : Realm) (s : JSString) (fresh : h.objects o = none) :
    Runs δ h (toObject r (.string s)) (h.set o (initial s (some r.stringProto))) (.ok o) :=
  create δ s _ fresh

theorem constructed (δ : Dispatch) (r : Realm) (s : JSString)
    (resolved : Runs δ h (getPrototypeFromConstructor r ctor Realm.stringProto) h' (.ok proto))
    (fresh : h'.objects o = none) :
    Runs δ h (stringConstructor r (some ctor) [.string s])
      (h'.set o (initial s (some proto))) (.ok (.object o)) := by
  apply Runs.bind_normal resolved
  exact .step (.alloc fresh) .done

theorem unbox (δ : Dispatch) (live : h.objects o = some c) (shape : Shape s c) :
    Runs δ h (thisStringValue (.object o)) h (.ok s) := by
  refine .step (.read live) ?_
  simp only [Program.bind,shape.stringData]
  exact .done

/-- A specification-side query over the sequence of virtual names.
No numeric scanner, Number conversion or Unicode decoding enters it. -/
def locate (s : JSString) (key : Key) : Option (Fin s.val.length) :=
  (List.finRange s.val.length).find? fun i => unitName s i == key

theorem locate_some {k : Key} {i : Fin s.val.length} :
    locate s k = some i ↔ unitName s i = k := by
  constructor
  · intro h
    exact eq_of_beq (List.find?_some (p := fun j => unitName s j == k) h)
  · intro same
    cases eq : locate s k with
    | none =>
      obtain miss := List.find?_eq_none.mp eq i (List.mem_finRange _)
      simp [same] at miss
    | some j => exact congrArg some (unit_injective _ _ ((eq_of_beq (List.find?_some (p := fun j => unitName s j == k) eq)).trans same.symm))

def virtualOwn (s : JSString) (k : Key) : Option Property :=
  (locate s k).map (unitProperty s)

def own (s : JSString) (c : Cell) (k : Key) : Option Property :=
  (c.base.own k).or (virtualOwn s k)

theorem own_unit (shape : Shape s c) (i : Fin s.val.length) :
    own s c (unitName s i) = some (unitProperty s i) := by
  unfold own virtualOwn
  rw [shape.virtual,(locate_some.mpr rfl)]
  rfl

theorem own_length (shape : Shape s c) : own s c lengthKey = some (lengthProperty s) := by
  rw [own,shape.length]; rfl

def classify (s : JSString) (a : Option Number) : Option (Fin s.val.length) := do
  let n ← a
  if !n.isIntegral || n == .negZero || n.intForBits < 0 then return ← none
  let i := n.intForBits.toNat
  if ok : i < s.val.length then return ⟨i,ok⟩
  none

theorem classify_some {a : Option Number} (i : Fin s.val.length) :
    classify s a = some i ↔ ∃ n, a = some n ∧ Index.At n i.val := by
  cases a with
  | none => simp [classify]
  | some n =>
    simp only [Option.some.injEq,exists_eq_left',← Index.typed_index_iff,Index.typed_test]
    simp only [classify,Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i fail
      simp at fail
      simp
      grind
    · rename_i success
      simp at success
      split
      · simp [Fin.ext_iff,success]
      · simp [success]
        omega

theorem classify_eq {a : Option Number} {name : JSString}
    (answer : Index.Canonical choice name a) : classify s a = locate s (.str name) := by
  apply Option.ext
  intro i
  rw [classify_some,locate_some]
  have small := Nat.lt_trans i.isLt s.property
  have exactIndex := Index.canonical_index_iff answer i.val
  rw [and_iff_left small] at exactIndex
  rw [exactIndex]
  exact ⟨fun ok => Index.integer_unique_key (unit_index choice _) ok,
    fun same => same ▸ unit_index choice i⟩


/-- The result exists, is unique, and has no observable effect. -/
def Query (δ : Dispatch) (h : Heap) (p : Program α) (x : α) : Prop :=
  ∀ after out, Runs δ h p after out ↔ after = h ∧ out = .ok x

theorem Query.done (δ : Dispatch) (h : Heap) (x : α) : Query δ h (.done x) x := by
  intro after out
  constructor
  · intro run; cases run; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem Query.bind_iff {p : Program α} {x : α} (first : Query δ h p x)
    {next : α → Program β} {result : Outcome β} :
    Runs δ h (Program.bind p next) h' result ↔ Runs δ h (next x) h' result := by
  rw [Conventions.steps_iff]
  constructor
  · rintro ⟨mid,answer,run,tail⟩
    obtain ⟨rfl,rfl⟩ := (first _ _).mp run
    exact tail
  · intro tail
    exact ⟨_,_,(first _ _).mpr ⟨rfl,rfl⟩,tail⟩

theorem Query.bind {p : Program α} {x : α} (first : Query δ h p x)
    {next : α → Program β} {y : β} (second : Query δ h (next x) y) :
    Query δ h (Program.bind p next) y :=
  fun after out => first.bind_iff.trans (second after out)

private def classifyProgram (s : JSString) (a : Option Number) : Program (Option Property) := do
  let some n := a | return none
  if !n.isIntegral || n == .negZero || n.intForBits < 0 then return none
  let i := n.intForBits.toNat
  if h : i < s.val.length then return some (unitProperty s ⟨i,h⟩)
  return none

private theorem classify_done (s : JSString) (a : Option Number) :
    classifyProgram s a = .done ((classify s a).map (unitProperty s)) := by
  cases a with
  | none => rfl
  | some n =>
    simp only [classifyProgram,classify,Option.bind_eq_bind,Option.bind_some]
    split
    · rfl
    · split <;> rfl

theorem virtual_query (r : Realm) (δ : Dispatch) (h : Heap) (s : JSString) (k : Key) :
    Query δ h (stringGetOwnProperty r s k) (virtualOwn s k) := by
  cases k with
  | sym id =>
    have absent : locate s (.sym id) = none := by
      cases found : locate s (.sym id) with
      | none => rfl
      | some i => have impossible := locate_some.mp found; contradiction
    rw [virtualOwn,absent]; exact Query.done _ _ _
  | str name =>
    intro after out
    change Runs δ h (Program.bind (interpret (canonicalNumericIndexString r.options name))
      (classifyProgram s)) after out ↔ _
    rw [Conventions.steps_iff]
    constructor
    · rintro ⟨mid,answer,front,tail⟩
      obtain ⟨rfl,a,rfl,valid⟩ := (Index.canonical_runs _ _ _ _ _ _).mp front
      change Runs _ _ (classifyProgram s a) _ _ at tail
      rw [classify_done,classify_eq valid] at tail
      exact (Query.done _ _ _ _ _).mp tail
    · rintro ⟨rfl,rfl⟩
      obtain ⟨a,valid⟩ := Index.canonical_total r.options.roundUp name
      refine ⟨_,_,(Index.canonical_runs _ _ _ _ _ _).mpr ⟨rfl,a,rfl,valid⟩,?_⟩
      rw [Conventions.continueWith,classify_done,classify_eq valid]
      exact .done

theorem own_query (r : Realm) (δ : Dispatch) (h : Heap) (s : JSString) (c : Cell) (k : Key) :
    Query δ h (stringOwn r c s k) (own s c k) := by
  unfold stringOwn own
  cases c.base.own k with
  | none => exact virtual_query r _ _ _ _
  | some p => exact Query.done _ _ _

/-- Abstract over the ambient realm chosen by an execution context. -/
def UsesString (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell) (s : JSString)
    (r : Realm) : Prop :=
  ∀ {α : Type} (m : Method α), δ.body h.contexts o c m = stringBody r o c s m

theorem ecma_string (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (h : Heap) (o : ObjectId) (shape : Shape s c) :
    UsesString (ecmaDispatch r opts host sort) h o c s
      ((h.contexts.head?.map ExecutionContext.realm).getD r) := by
  intro α m
  simp only [ecmaDispatch,runtimeDispatch,shape.stringData,shape.ordinarySlots,objectDispatch]
  rfl

private def callLaw (δ : Dispatch) (h h' : Heap) {α : Type} (op : Command α)
    (result : Outcome α) : Prop :=
  match op with
  | .invoke o m => ∃ c body, h.objects o = some c ∧
      δ.body h.contexts o c m = some body ∧ Runs δ h body h' result
  | .write o c => h' = h.set o c ∧ result = .ok ()
  | .newObject c => ∃ o, h.objects o = none ∧ h' = h.set o c ∧ result = .ok o
  | _ => True

private theorem call_law {op : Command α} {result : Outcome α}
    (exec : Executes δ h op h' result) : callLaw δ h h' op result := by
  cases exec <;> try exact trivial
  · exact ⟨rfl,rfl⟩
  · exact ⟨_,by assumption,rfl,rfl⟩
  · exact ⟨_,_,by assumption,by assumption,by assumption⟩

theorem create_iff (s : JSString) (proto : Option ObjectId) :
    Runs δ h (stringCreate s proto) h' out ↔
      ∃ o, h.objects o = none ∧ h' = h.set o (initial s proto) ∧ out = .ok o := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      cases tail
      exact call_law cmd
  · rintro ⟨o,fresh,rfl,rfl⟩
    exact create _ _ _ fresh

theorem invoke_iff {m : Method α} {p : Program α} {out : Outcome α}
    (found : h.objects o = some c) (body : δ.body h.contexts o c m = some p) :
    Runs δ h (invoke o m) h' out ↔ Runs δ h p h' out := by
  constructor
  · intro run
    cases run with
    | step invoked tail =>
      cases tail
      have info := call_law invoked
      simp only [callLaw,found,Option.some.injEq] at info
      obtain ⟨_,_,rfl,method,run⟩ := info
      rw [body] at method
      cases method
      exact run
  · intro run
    exact .step (.invoke found body run) .done

variable {r : Realm}

theorem own_invocation (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (k : Key) : Query δ h (invoke o (.own k)) (own s c k) :=
  fun _ _ => (invoke_iff (p := stringOwn r c s k) live (dispatch (.own k))).trans
    (own_query _ _ _ _ _ _ _ _)

theorem string_invariant (live : h.objects o = some c) (shape : Shape s c)
    (dispatch : UsesString δ h o c s r) : stringObject δ h o c s := by
  have fixed (k : Key) (p : Property) (eq : own s c k = some p) : fixedOwn δ h o k p := by
    have result := own_invocation live dispatch k
    rw [eq] at result
    exact ⟨(result _ _).mpr ⟨rfl,rfl⟩,fun h' out => (result h' out).mp⟩
  exact ⟨live,shape.stringData,shape.ordinarySlots,shape.callable,shape.constructor,
    fixed _ _ (own_length shape),fun i => fixed _ _ (own_unit shape i)⟩


def virtualKeys (s : JSString) : List Key := (List.finRange s.val.length).map (unitName s)

theorem virtual_key {k : Key} : k ∈ virtualKeys s ↔ ∃ i, unitName s i = k := by
  simp [virtualKeys,List.mem_finRange]

theorem virtual_unique (s : JSString) : (virtualKeys s).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange _).imp (fun eq same => eq (unit_injective _ _ same))

theorem virtual_index_order (s : JSString) (choice : NumericText.Choice) :
    (virtualKeys s).length = s.val.length ∧
      ∀ i (valid : i < (virtualKeys s).length),
        Index.IntegerIndex choice (virtualKeys s)[i] i := by
  constructor
  · simp [virtualKeys]
  intro i valid
  simp only [virtualKeys,List.getElem_map,List.getElem_finRange]
  exact unit_index choice _

private theorem format_unit (δ : Dispatch) (h : Heap) (i : Fin s.val.length) :
    Query δ h (indexKey i.val) (unitName s i) := by
  let choice : NumericText.Choice := fun _ _ => false
  intro after out
  rw [Index.index_key_iff choice _ _ _ _ (Nat.lt_trans i.isLt s.property)]
  refine and_congr_right fun _ => ⟨?_,fun eq => ⟨_,eq,unit_index choice i⟩⟩
  rintro ⟨k,rfl,ok⟩
  rw [Index.integer_unique_key ok (unit_index choice i)]

private theorem format_units (δ : Dispatch) (h : Heap) (items : List (Fin s.val.length))
    (acc : List Key) :
    Query δ h (List.mapM.loop indexKey (items.map Fin.val) acc)
      (acc.reverse ++ items.map (unitName s)) := by
  induction items generalizing acc with
  | nil => simp only [List.map_nil,List.append_nil]; exact Query.done _ _ _
  | cons i items ih =>
    rw [List.map_cons,List.mapM.loop,List.map_cons]
    apply Query.bind (format_unit δ h i)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (unitName s i :: acc)

theorem virtual_query_keys (δ : Dispatch) (h : Heap) (s : JSString) :
    Query δ h ((List.range s.val.length).mapM indexKey) (virtualKeys s) := by
  have range : List.range s.val.length = (List.finRange s.val.length).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intros; simp
  rw [range]
  exact format_units δ h _ []

theorem stored_distinct (shape : Shape s c) (mem : k ∈ c.base.ownPropertyKeys)
    (i : Fin s.val.length) : unitName s i ≠ k := by
  intro eq
  rw [← eq,ordinaryKeysDomain,shape.virtual] at mem
  contradiction

theorem stored_index (shape : Shape s c) (mem : k ∈ c.base.ownPropertyKeys)
    (index : Ordinary.arrayIndex k = some i) : s.val.length ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  let choice : NumericText.Choice := fun _ _ => false
  have actual := ((Index.fast_path choice _ _).mp index).1
  exact stored_distinct shape mem ⟨i,lt⟩ (Index.integer_unique_key (unit_index choice _) actual)

def keys (s : JSString) (c : Cell) : List Key := virtualKeys s ++ c.base.ownPropertyKeys

theorem keys_query (δ : Dispatch) (h : Heap) (shape : Shape s c) :
    Query δ h (stringKeys c s) (keys s c) := by
  have same : (c.base.ownPropertyKeys.filter fun k =>
      match Ordinary.arrayIndex k with | none => true | some i => decide (i ≥ s.val.length)) =
      c.base.ownPropertyKeys := by
    apply List.filter_eq_self.mpr
    intro k mem
    cases eq : Ordinary.arrayIndex k with
    | none => rfl
    | some i => exact decide_eq_true (stored_index shape mem eq)
  unfold stringKeys
  apply Query.bind (virtual_query_keys δ h s)
  unfold keys
  rw (occs := .pos [2]) [← same]
  exact Query.done _ _ _

theorem keys_invocation (live : h.objects o = some c) (shape : Shape s c)
    (dispatch : UsesString δ h o c s r) : Query δ h (invoke o .ownKeys) (keys s c) :=
  fun _ _ => (invoke_iff (p := stringKeys c s) live (dispatch .ownKeys)).trans
    (keys_query _ _ shape _ _)

theorem keys_unique (shape : Shape s c) : (keys s c).Nodup := by
  refine List.nodup_append.mpr ⟨virtual_unique s,ordinaryKeysUnique _,?_⟩
  intro a mem b stored
  obtain ⟨i,rfl⟩ := virtual_key.mp mem
  exact stored_distinct shape stored i

theorem keys_domain (s : JSString) (c : Cell) (k : Key) :
    k ∈ keys s c ↔ (own s c k).isSome = true := by
  rw [keys,List.mem_append,virtual_key,ordinaryKeysDomain,own,virtualOwn]
  simp only [← locate_some,← Option.isSome_iff_exists]
  cases locate s k <;> cases c.base.own k <;> simp

theorem keys_observed (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (k : Key) : k ∈ keys s c ↔ observableOwn δ h o k := by
  rw [keys_domain,Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,eq⟩
    exact ⟨p,h,(own_invocation live dispatch k _ _).mpr ⟨rfl,by rw [eq]⟩⟩
  · rintro ⟨p,finish,query⟩
    obtain ⟨_,eq⟩ := (own_invocation live dispatch k _ _).mp query
    exact ⟨p,(Except.ok.inj eq).symm⟩

def storedNumeric (c : Cell) : List (Nat × Key) :=
  (Keys.numeric c.base.order).mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem keys_order (s : JSString) (c : Cell) :
    keys s c = virtualKeys s ++ (storedNumeric c).map Prod.snd ++
      Keys.other c.base.order ++ Keys.symbols c.base.order := by
  simp only [keys,Ordinary.ownPropertyKeys,List.append_assoc]
  rfl

theorem numeric_exact (shape : Shape s c) (choice : NumericText.Choice) (i : Nat) (k : Key) :
    (i,k) ∈ storedNumeric c ↔ k ∈ c.base.order ∧ Index.ArrayIndex choice k i ∧ s.val.length ≤ i := by
  rw [storedNumeric,(List.mergeSort_perm _ _).mem_iff,Keys.numeric,List.mem_filterMap]
  constructor
  · rintro ⟨j,mem,hit⟩
    obtain ⟨n,eq,same⟩ := Option.map_eq_some_iff.mp hit
    cases same
    exact ⟨mem,(Index.fast_path choice _ _).mp eq,
      stored_index shape ((ordinaryKeysPerm _).mem_iff.mpr mem) eq⟩
  · rintro ⟨mem,ok,_⟩
    exact ⟨k,mem,by rw [(Index.fast_path choice _ _).mpr ok];rfl⟩

theorem numeric_order (c : Cell) :
    (storedNumeric c).Pairwise (fun a b => a.1 ≤ b.1) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat × Key => decide (a.1 ≤ b.1))
    (by simp; intros; omega) (by simp; intros; omega) (Keys.numeric c.base.order)
  simpa only [storedNumeric,decide_eq_true_eq] using h

theorem initial_keys (s : JSString) (proto : Option ObjectId) :
    keys s (initial s proto) = virtualKeys s ++ [lengthKey] := by
  have eq : (initial s proto).base.ownPropertyKeys = [lengthKey] := by
    exact List.perm_singleton.mp (ordinaryKeysPerm _)
  rw [keys,eq]

theorem length_exact (s : JSString) :
    Index.At (Number.ofInt s.val.length) s.val.length := Index.at_ofInt _ s.property

theorem virtual_length (s : JSString) : virtualOwn s lengthKey = none := by
  unfold virtualOwn
  cases eq : locate s lengthKey with
  | none => rfl
  | some i => exact False.elim (length_not_index i (locate_some.mp eq))

theorem virtual_unit (i : Fin s.val.length) :
    virtualOwn s (unitName s i) = some (unitProperty s i) := by
  rw [virtualOwn,locate_some.mpr rfl]
  rfl

theorem prototype (live : h.objects o = some c) (dispatch : UsesString δ h o c s r) :
    Query δ h (invoke o .getProto) c.base.prototype :=
  fun _ _ => (invoke_iff (p := .done c.base.prototype) live (dispatch .getProto)).trans
    (Query.done _ _ _ _ _)

theorem own_data_get (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (found : own s c k = some ⟨.data v w,e,b⟩) (recv : Value) :
    Query δ h (invoke o (.get k recv)) v := by
  have desc := own_invocation live dispatch k
  rw [found] at desc
  intro after out
  rw [invoke_iff (p := ordinaryGet o k recv) live (dispatch (.get k recv))]
  unfold ordinaryGet
  refine desc.bind_iff.trans ?_
  exact Query.done _ _ _ _ _

theorem inherited_get (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (absent : own s c k = none) (parent : c.base.prototype = some proto) (recv : Value) :
    behavesAs δ h (invoke o (.get k recv)) (invoke proto (.get k recv)) := by
  have desc := own_invocation live dispatch k
  have base := prototype live dispatch
  rw [absent] at desc
  rw [parent] at base
  intro after out
  rw [invoke_iff (p := ordinaryGet o k recv) live (dispatch (.get k recv))]
  unfold ordinaryGet
  refine desc.bind_iff.trans ?_
  exact base.bind_iff

theorem own_frozen_set (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (found : own s c k = some ⟨.data old false,e,b⟩) (recv v : Value) :
    Query δ h (invoke o (.set k v recv)) false := by
  have desc := own_invocation live dispatch k
  rw [found] at desc
  intro after out
  rw [invoke_iff (p := ordinarySet o k v recv) live (dispatch (.set k v recv))]
  unfold ordinarySet
  refine desc.bind_iff.trans ?_
  exact Query.done _ _ _ _ _

private def deleteAfter (o : ObjectId) (c : Cell) (k : Key) (desc : Option Property) :
    Program Bool := do
  let some p := desc | return true
  if !p.configurable then return false
  write o { c with base := c.base.remove k }
  return true

theorem delete_reference (live : h.objects o = some c) (shape : Shape s c)
    (dispatch : UsesString δ h o c s r) (k : Key) :
    ∃ body, ordinaryReference o c (.delete k) = some body ∧
      behavesAs δ h (stringDelete r o c s k) body := by
  refine ⟨Program.bind (invoke o (.own k)) (deleteAfter o c k),?_,?_⟩
  · unfold deleteAfter
    simp only [ordinaryReference,shape.stringData]
    rfl
  intro after out
  exact ((own_query r δ h s c k).bind_iff (next := deleteAfter o c k)).trans
    ((own_invocation live dispatch k).bind_iff (next := deleteAfter o c k)).symm

theorem methods (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (live : h.objects o = some c) (shape : Shape s c) :
    MethodTable r opts (ecmaDispatch r opts host sort) h o c (fun _ => False) := by
  have body : UsesString _ h o c s _ := ecma_string r opts host sort h o shape
  refine ⟨live,fun yes => by rw [shape.constructor] at yes; contradiction,?_⟩
  intro α m has
  rw [body m]
  cases m <;> simp only [hasMethod,essential,shape.callable,shape.constructor] at has <;>
    try contradiction
  all_goals refine ⟨_,rfl,False.elim,fun _ => ?_⟩
  all_goals simp only [prescribed,family,shape.stringData,implementation]
  all_goals first
    | exact delete_reference live shape body _
    | exact ⟨_,rfl,fun _ _ => Iff.rfl⟩
    | exact ⟨_,body _,fun _ _ => Iff.rfl⟩

theorem created (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (s : JSString) (proto : Option ObjectId)
    (fresh : h.objects o = none) :
    let δ := ecmaDispatch r opts host sort
    let after := h.set o (initial s proto)
    Runs δ h (stringCreate s proto) after (.ok o) ∧
    MethodTable r opts δ after o (initial s proto) (fun _ => False) ∧
    stringObject δ after o (initial s proto) s ∧
    Query δ after (invoke o .getProto) proto ∧
    Query δ after (invoke o .extensible) true ∧
    Query δ after (invoke o .ownKeys) (virtualKeys s ++ [lengthKey]) := by
  have live := h.get_set o (initial s proto)
  have shape := shape_initial s proto
  have body : UsesString _ _ o _ s _ := ecma_string r opts host sort (h.set o (initial s proto)) o shape
  refine ⟨create _ s proto fresh,methods _ _ _ _ live shape,string_invariant live shape body,
    prototype live body,?_,?_⟩
  · exact fun _ _ => (invoke_iff (p := .done true) live (body .extensible)).trans
      (Query.done _ _ _ _ _)
  · rw [← initial_keys s proto]
    exact keys_invocation live shape body

/-- The optional ordinary store is present exactly when the method writes
to the heap. In particular, compatible virtual redefinitions return true
without causing a write. -/
structure Update where
  accepted : Bool
  store : Option Ordinary

def Update.finish (u : Update) (h : Heap) (o : ObjectId) (c : Cell) : Heap :=
  match u.store with
  | some base => h.set o { c with base }
  | none => h

def Update.correct (u : Update) (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell)
    (p : Program Bool) : Prop :=
  ∀ after out, Runs δ h p after out ↔ after = u.finish h o c ∧ out = .ok u.accepted

def Update.valid (u : Update) (s : JSString) (c : Cell) : Prop :=
  ∀ base, u.store = some base → Shape s { c with base } ∧ Preserves c.base base

theorem Update.preserved {u : Update} {p : Program Bool} (live : h.objects o = some c)
    (shape : Shape s c) (exactRun : u.correct δ h o c p) (valid : u.valid s c)
    (run : Runs δ h p h' result) :
    ∃ next, h'.objects o = some next ∧ Shape s next ∧ Preserves c.base next.base := by
  obtain ⟨rfl,_⟩ := (exactRun _ _).mp run
  unfold finish
  cases hit : u.store with
  | none => exact ⟨c,live,shape,.refl _⟩
  | some base => exact ⟨_,h.get_set o _,valid base hit⟩

private theorem write_true (δ : Dispatch) (live : h.objects o = some c) (base : Ordinary) :
    Update.correct ⟨true,some base⟩ δ h o c (do write o {c with base}; return true) := by
  intro after out
  constructor
  · intro run
    cases run with
    | step written tail =>
      have info := call_law written
      simp only [callLaw] at info
      obtain ⟨rfl,rfl⟩ := info
      cases tail
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .step (.write live) .done

def define (s : JSString) (c : Cell) (k : Key) (d : Descriptor) : Update :=
  match virtualOwn s k with
  | some p => ⟨d.compatible c.base.extensible (some p),none⟩
  | none =>
    match d.validate c.base.extensible (c.base.own k) with
    | none => ⟨false,none⟩
    | some p => ⟨true,some (c.base.put k p)⟩

theorem define_correct (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (k : Key) (d : Descriptor) :
    (define s c k d).correct δ h o c (invoke o (.defineOwn k d)) := by
  intro after out
  rw [invoke_iff (p := stringDefine r o c s k d) live (dispatch (.defineOwn k d))]
  unfold stringDefine
  refine (virtual_query r δ h s k).bind_iff.trans ?_
  unfold define
  cases virtualOwn s k with
  | some p => exact Query.done _ _ _ _ _
  | none =>
    unfold Ordinary.defineOwnProperty
    cases d.validate c.base.extensible (c.base.own k) with
    | none => exact Query.done _ _ _ _ _
    | some p => exact write_true δ live _ after out

theorem define_valid (shape : Shape s c) (k : Key) (d : Descriptor) :
    (define s c k d).valid s c := by
  intro base result
  unfold define at result
  split at result
  · contradiction
  next absent =>
    split at result
    · contradiction
    next p valid =>
      cases result
      constructor
      · refine ⟨shape.stringData,shape.ordinarySlots,shape.callable,shape.constructor,?_,?_⟩
        · by_cases same : lengthKey = k
          · subst k
            rw [shape.length] at valid
            have frozen : p = lengthProperty s := Descriptor.frozen_data _ _ _ _ _ valid
            simp [Ordinary.put,frozen]
          · simp [Ordinary.put,same,shape.length]
        · intro i
          have diff : unitName s i ≠ k := by
            intro eq
            subst k
            rw [virtual_unit] at absent
            contradiction
          simp [Ordinary.put,diff,shape.virtual]
      · have pres := preserves_define c.base k d
        rw [Ordinary.defineOwnProperty,valid] at pres
        exact pres

theorem define_unit (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (i : Fin s.val.length) (d : Descriptor) :
    Query δ h (invoke o (.defineOwn (unitName s i) d))
      (d.compatible c.base.extensible (some (unitProperty s i))) := by
  have ok := define_correct live dispatch (unitName s i) d
  rw [define,virtual_unit] at ok
  exact ok

theorem frozen_compatible (d : Descriptor) (e : Bool) (v : Value) (enum : Bool) :
    let p : Property := ⟨.data v false,enum,false⟩
    d.compatible e (some p) = true ↔ d.merge p = p := by
  intro p
  constructor
  · intro ok
    have valid : d.validate e (some p) = some (d.merge p) := by
      unfold Descriptor.compatible Descriptor.validate at ok
      unfold Descriptor.validate
      split <;> simp_all
    exact Descriptor.frozen_data _ _ _ _ _ valid
  · intro same
    simp [Descriptor.compatible,Descriptor.validate,same,allowed_self]

def delete (s : JSString) (c : Cell) (k : Key) : Update :=
  match own s c k with
  | none => ⟨true,none⟩
  | some p => if p.configurable then ⟨true,some (c.base.remove k)⟩ else ⟨false,none⟩

theorem delete_correct (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (k : Key) : (delete s c k).correct δ h o c (invoke o (.delete k)) := by
  intro after out
  rw [invoke_iff (p := stringDelete r o c s k) live (dispatch (.delete k))]
  refine ((own_query r δ h s c k).bind_iff (next := deleteAfter o c k)).trans ?_
  unfold delete deleteAfter
  cases own s c k with
  | none => exact Query.done _ _ _ _ _
  | some p =>
    obtain ⟨f,e,b⟩ := p
    cases b with
    | false => exact Query.done _ _ _ _ _
    | true => exact write_true δ live _ after out

theorem delete_valid (shape : Shape s c) (k : Key) :
    (delete s c k).valid s c := by
  intro base result
  unfold delete at result
  split at result
  · contradiction
  next p found =>
    split at result
    next yes =>
      cases result
      constructor
      · refine ⟨shape.stringData,shape.ordinarySlots,shape.callable,shape.constructor,?_,?_⟩
        · have diff : lengthKey ≠ k := by
            intro eq
            subst k
            rw [own_length shape] at found
            cases found
            contradiction
          simp [Ordinary.remove,diff,shape.length]
        · intro i
          simp [Ordinary.remove,shape.virtual]
      · have stored : c.base.own k = some p := by
          unfold own virtualOwn at found
          cases hit : c.base.own k with
          | none =>
            rw [hit] at found
            cases pos : locate s k <;> rw [pos] at found <;> cases found
            contradiction
          | some q => rw [hit] at found; exact found
        have pres := preserves_delete c.base k
        rw [Ordinary.delete,stored] at pres
        simpa only [yes,↓reduceIte] using pres
    · contradiction

theorem frozen_delete (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (found : own s c k = some ⟨f,e,false⟩) :
    Query δ h (invoke o (.delete k)) false := by
  have ok := delete_correct live dispatch k
  rw [delete,found] at ok
  exact ok

/-- The intrinsic constructor has its own non-writable, non-configurable
prototype property. Its actual [[Construct]] run enters the built-in
context and obtains that property through ordinary [[Get]]. -/
structure Installed (r : Realm) (c : Cell) : Prop where
  code : c.flavor = .builtin .stringCtor
  realm : c.realm = some r
  constructor : c.constructor = true
  proto : c.base.own (key "prototype") =
    some ⟨.data (.object r.stringProto) false,false,false⟩

theorem new_string (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (s : JSString) (live : h.objects r.stringConstructor = some c)
    (installed : Installed r c) (fresh : h.objects o = none) :
    Runs (ecmaDispatch r opts host sort) h (construct r.stringConstructor [.string s])
      (h.set o (initial s (some r.stringProto))) (.ok o) := by
  let δ := ecmaDispatch r opts host sort
  let ctor := r.stringConstructor
  let ctx : ExecutionContext := {realm := r,function := some ctor}
  let stack := ctx :: h.contexts
  let entered := {h with contexts := stack}
  have body {α} (m : Method α) :
      δ.body stack ctor c m = builtinBody ctor c .stringCtor m opts := by
    simp only [δ,ecmaDispatch,runtimeDispatch,installed.code]
  have property : Runs δ entered (invoke ctor (.own (key "prototype"))) entered
      (.ok (some ⟨.data (.object r.stringProto) false,false,false⟩)) := by
    rw [invoke_iff (p := .done (c.base.own (key "prototype"))) (h := entered) (c := c)
      live (body (.own _)),installed.proto]
    exact .done
  have lookup : Runs δ entered (get ctor (key "prototype")) entered (.ok (.object r.stringProto)) := by
    unfold get
    rw [invoke_iff (p := ordinaryGet ctor _ _) (h := entered) (c := c) live (body (.get _ _))]
    apply Runs.bind_normal property
    exact .done
  have resolved : Runs δ entered (getPrototypeFromConstructor r ctor Realm.stringProto)
      entered (.ok r.stringProto) := by
    apply Runs.bind_normal lookup
    exact .done
  let action : Program ObjectId := do requireObject (← stringConstructor r (some ctor) [.string s])
  have created : Runs δ entered action (entered.set o (initial s (some r.stringProto))) (.ok o) := by
    apply Runs.bind_normal (constructed δ r s resolved fresh)
    exact .done
  have actual := withContext_restores δ h _ ctx _ _ (created.expose_normal r)
  refine .step (.invoke live (body := withContext ctx (exposeThrow r action)) ?_ actual) .done
  simp only [ecmaDispatch,runtimeDispatch,installed.code,builtinBody,installed.realm,
    installed.constructor,↓reduceIte]
  rfl

theorem prevent_correct (live : h.objects o = some c) (dispatch : UsesString δ h o c s r) :
    Update.correct ⟨true,some c.base.preventExtensions⟩ δ h o c (invoke o .prevent) :=
  fun _ _ => (invoke_iff (p := saveChange o c (true,c.base.preventExtensions)) live
    (dispatch .prevent)).trans (write_true δ live _ _ _)

theorem prevent_valid (shape : Shape s c) :
    Update.valid ⟨true,some c.base.preventExtensions⟩ s c := by
  intro base eq
  cases eq
  exact ⟨⟨shape.stringData,shape.ordinarySlots,shape.callable,shape.constructor,
    shape.length,shape.virtual⟩,preserves_prevent _⟩

def setPrototype (c : Cell) (proto : Option ObjectId) (cycle : Bool) : Update :=
  if c.base.prototype = proto then ⟨true,none⟩
  else if !c.base.extensible || cycle then ⟨false,none⟩
  else ⟨true,some { c.base with prototype := proto }⟩

/-- Only the branch that traverses the prototype chain needs an
observation of that chain. A host changing state during traversal is
outside this pure-query lemma. -/
def CycleQuery (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell)
    (proto : Option ObjectId) (cycle : Bool) : Prop :=
  c.base.prototype ≠ proto → c.base.extensible = true →
  match proto with
  | none => cycle = false
  | some p => Query δ h (invoke p (.protoCycle o)) cycle

theorem setPrototype_correct (live : h.objects o = some c) (dispatch : UsesString δ h o c s r)
    (chain : CycleQuery δ h o c proto cycle) :
    (setPrototype c proto cycle).correct δ h o c (invoke o (.setProto proto)) := by
  intro after out
  rw [invoke_iff (p := ordinarySetPrototypeOf o c proto) live (dispatch (.setProto proto))]
  unfold setPrototype ordinarySetPrototypeOf
  split
  · exact Query.done _ _ _ _ _
  next diff =>
    cases ext : c.base.extensible with
    | false => exact Query.done _ _ _ _ _
    | true =>
      specialize chain diff ext
      cases proto with
      | none =>
        change cycle = false at chain
        subst cycle
        exact write_true δ live _ _ _
      | some parent =>
        change Query δ h (invoke parent (.protoCycle o)) cycle at chain
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        refine chain.bind_iff.trans ?_
        cases cycle
        · exact write_true δ live _ _ _
        · exact Query.done _ _ _ _ _

theorem setPrototype_valid (shape : Shape s c) (proto : Option ObjectId) (cycle : Bool) :
    (setPrototype c proto cycle).valid s c := by
  intro base eq
  unfold setPrototype at eq
  split at eq
  · contradiction
  split at eq
  · contradiction
  next ok =>
    cases eq
    simp at ok
    exact ⟨⟨shape.stringData,shape.ordinarySlots,shape.callable,shape.constructor,
      shape.length,shape.virtual⟩,preserves_proto _ _ (.inl ok.1)⟩

/-- Every direct operation on the String object's stored descriptors,
extensibility and prototype. For SetPrototypeOf the cycle test must be a
query, as in the preceding single-operation theorem. -/
inductive Edit (δ : Dispatch) (o : ObjectId) (c : Cell) (h : Heap) : Heap → Prop where
  | define (run : Runs δ h (invoke o (.defineOwn k d)) finish out) : Edit δ o c h finish
  | delete (run : Runs δ h (invoke o (.delete k)) finish out) : Edit δ o c h finish
  | prevent (run : Runs δ h (invoke o .prevent) finish out) : Edit δ o c h finish
  | setProto (chain : CycleQuery δ h o c proto cycle)
      (run : Runs δ h (invoke o (.setProto proto)) finish out) : Edit δ o c h finish

theorem Edit.preserved (live : h.objects o = some c) (shape : Shape s c)
    (dispatch : UsesString δ h o c s r) (step : Edit δ o c h h') :
    ∃ next, h'.objects o = some next ∧ Shape s next ∧ Preserves c.base next.base := by
  cases step with
  | define run =>
    exact Update.preserved live shape (define_correct live dispatch _ _)
      (define_valid shape _ _) run
  | delete run =>
    exact Update.preserved live shape (delete_correct live dispatch _)
      (delete_valid shape _) run
  | prevent run =>
    exact Update.preserved live shape (prevent_correct live dispatch)
      (prevent_valid shape) run
  | setProto chain run =>
    exact Update.preserved live shape (setPrototype_correct live dispatch chain)
      (setPrototype_valid shape _ _) run

inductive Edits (δ : Dispatch) (o : ObjectId) : Heap → Heap → Prop where
  | refl : Edits δ o start start
  | cons (live : start.objects o = some cell) (step : Edit δ o cell start mid) (rest : Edits δ o mid finish) :
      Edits δ o start finish

theorem unchanged (r : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sort : Option Sort.Policy) (live : h.objects o = some c) (shape : Shape s c)
    (steps : Edits (ecmaDispatch r opts host sort) o h h') :
    ∃ next, h'.objects o = some next ∧ Shape s next ∧ Preserves c.base next.base ∧
      stringObject (ecmaDispatch r opts host sort) h' o next s := by
  induction steps generalizing c with
  | refl => exact ⟨_,live,shape,.refl _,string_invariant live shape
      (ecma_string r opts host sort _ o shape)⟩
  | cons found step _ ih =>
    rw [live] at found
    cases found
    obtain ⟨next,now,ok,pres⟩ := step.preserved live shape (ecma_string r opts host sort _ o shape)
    obtain ⟨last,finish,valid,pres',frozen⟩ := ih now ok
    exact ⟨last,finish,valid,pres.trans pres',frozen⟩

theorem strict_numeric_order (shape : Shape s c) :
    (storedNumeric c).Pairwise (fun a b => a.1 < b.1) := by
  have all := keys_unique shape
  rw [keys_order] at all
  have nodup : ((storedNumeric c).map Prod.snd).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp all).1).1).2.1
  apply ((numeric_order c).and (List.pairwise_map.mp nodup)).imp_of_mem
  let choice : NumericText.Choice := fun _ _ => false
  rintro ⟨a,k⟩ ⟨b,j⟩ x y ⟨le,diff⟩
  refine Nat.lt_of_le_of_ne le ?_
  intro eq
  change a = b at eq
  subst b
  exact diff (Index.integer_unique_key ((numeric_exact shape choice a k).mp x).2.1.1
    ((numeric_exact shape choice a j).mp y).2.1.1)

theorem chronological (c : Cell) :
    (Keys.other c.base.order).Sublist c.base.order ∧
      (Keys.symbols c.base.order).Sublist c.base.order :=
  ⟨List.filter_sublist,List.filter_sublist⟩

theorem unit_nonarray (i : Fin s.val.length) :
    Ordinary.arrayIndex (unitName s i) = none ↔ 2^32-1 ≤ i.val := by
  let choice : NumericText.Choice := fun _ _ => false
  constructor
  · intro absent
    have large : ¬ i.val ≤ 2^32-2 := fun le => by
      have some := (Index.fast_path choice _ _).mpr ⟨unit_index choice i,le⟩
      rw [absent] at some
      contradiction
    omega
  · intro large
    cases found : Ordinary.arrayIndex (unitName s i) with
    | none => rfl
    | some n =>
      have index := (Index.fast_path choice _ _).mp found
      have eq := Index.integer_unique_value index.1 (unit_index choice i)
      have bound := index.2
      omega

theorem stored_or_virtual (s : JSString) (c : Cell) (k : Key) :
    (own s c k).isSome = true ↔ k ∈ virtualKeys s ∨ k ∈ c.base.order := by
  rw [← keys_domain,keys,List.mem_append,(ordinaryKeysPerm _).mem_iff]

theorem symbols_exact (s : JSString) (c : Cell) (sym : SymbolId) :
    Key.sym sym ∈ Keys.symbols c.base.order ↔ (own s c (.sym sym)).isSome = true := by
  have absent : Key.sym sym ∉ virtualKeys s := by
    intro hit
    obtain ⟨i,eq⟩ := virtual_key.mp hit
    contradiction
  simp [Keys.symbols,stored_or_virtual,absent]

theorem other_exact (s : JSString) (c : Cell) (name : JSString)
    (disjoint : Key.str name ∉ virtualKeys s) :
    Key.str name ∈ Keys.other c.base.order ↔
    (own s c (.str name)).isSome = true ∧ Ordinary.arrayIndex (.str name) = none := by
  simp [Keys.other,stored_or_virtual,disjoint]

/-- Up through length 2^32 - 1, every own string key that is not an
array index really is included in the chronological pass. -/
theorem other_complete (s : JSString) (c : Cell) (small : s.val.length < 2^32)
    (name : JSString) :
    Key.str name ∈ Keys.other c.base.order ↔
    (own s c (.str name)).isSome = true ∧ Ordinary.arrayIndex (.str name) = none := by
  by_cases absent : Key.str name ∉ virtualKeys s
  · exact other_exact s c name absent
  obtain ⟨i,eq⟩ := virtual_key.mp (Classical.not_not.mp absent)
  have indexed : Ordinary.arrayIndex (.str name) ≠ none := by
    rw [← eq,Ne,unit_nonarray]
    omega
  simp [Keys.other,indexed]

theorem numeric_complete (shape : Shape s c) (choice : NumericText.Choice) (i : Nat) (k : Key) :
    (i,k) ∈ storedNumeric c ↔
      (own s c k).isSome = true ∧ Index.ArrayIndex choice k i ∧ s.val.length ≤ i := by
  rw [numeric_exact shape,stored_or_virtual]
  constructor
  · exact fun ⟨stored,ok,large⟩ => ⟨.inr stored,ok,large⟩
  · rintro ⟨hit,ok,large⟩
    refine ⟨hit.resolve_left ?_,ok,large⟩
    intro virtual
    obtain ⟨j,rfl⟩ := virtual_key.mp virtual
    have eq := Index.integer_unique_value ok.1 (unit_index choice j)
    omega

/-- In the pinned draft, [[OwnPropertyKeys]] appends every virtual
index in step 5. A reading of step 7 that also appends *all* own
non-array-index strings, including those virtual names which have no
chronological creation event, necessarily violates the no-duplicates
invariant once the string has 2^32 code units. The runtime's chronological
pass is over the ordinary property-creation order (keys_order). -/
theorem overlap (shape : Shape s c) (long : 2^32 ≤ s.val.length)
    (later : List Key)
    (all : ∀ name, (own s c (.str name)).isSome = true →
      Ordinary.arrayIndex (.str name) = none → Key.str name ∈ later) :
    ¬ (virtualKeys s ++ later).Nodup := by
  let i : Fin s.val.length := ⟨2^32-1,by omega⟩
  have first : unitName s i ∈ virtualKeys s := virtual_key.mpr ⟨i,rfl⟩
  have present : (own s c (unitName s i)).isSome = true := by rw [own_unit shape]; rfl
  have other : Ordinary.arrayIndex (unitName s i) = none := (unit_nonarray i).mpr (Nat.le_refl _)
  have second := all _ present other
  exact fun ok => (List.nodup_append.mp ok).2.2 _ first _ second rfl

end Ecma262.Runtime.StringInstances
