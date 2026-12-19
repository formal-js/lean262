module

public import Ecma262.Runtime.RealmStages.Allocation

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open RealmLayout StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def data (c : Cell) (k : Key) (v : Value) (w conf : Bool := true) : Cell :=
  {c with base := c.base.put k ⟨.data v w,false,conf⟩}

def errorCtor (r : Realm) (k : ErrorKind) : Cell :=
  builtFunction r (.errorCtor k) (if k == .base then r.functionProto else r.errorConstructor .base)
    k.arity k.name k.name

def errorProto (r : Realm) (k : ErrorKind) : Cell :=
  {base := Ordinary.create (some (if k == .base then r.objectProto else r.errorProto .base))}

def linkedCtor (r : Realm) (k : ErrorKind) : Cell :=
  data (errorCtor r k) (key "prototype") (.object (r.errorProto k)) false false

def withConstructor (r : Realm) (k : ErrorKind) : Cell :=
  data (errorProto r k) (key "constructor") (.object (r.errorConstructor k))

def withMessage (r : Realm) (k : ErrorKind) : Cell :=
  data (withConstructor r k) (key "message") (.string JSString.empty)

def linkedProto (r : Realm) (k : ErrorKind) : Cell :=
  data (withMessage r k) (key "name") (.string k.name)

def link (r : Realm) (h : Heap) (k : ErrorKind) : Heap :=
  let o := r.errorProto k
  let h₁ := h.set (r.errorConstructor k) (linkedCtor r k)
  ((h₁.set o (withConstructor r k)).set o (withMessage r k)).set o (linkedProto r k)

def linkErrors (r : Realm) (ks : List ErrorKind) : Program Unit := do
  for kind in ks do
    let ctor := r.errorConstructor kind
    let proto := r.errorProto kind
    installData ctor (key "prototype") (.object proto) false false
    installData proto (key "constructor") (.object ctor)
    installData proto (key "message") (.string JSString.empty)
    installData proto (key "name") (.string kind.name)

def linked (r : Realm) (h : Heap) (ks : List ErrorKind) : Heap :=
  ks.foldl (link r) h

def Prepared (r : Realm) (h : Heap) (k : ErrorKind) : Prop :=
  h.objects (r.errorConstructor k) = some (errorCtor r k) ∧
  h.objects (r.errorProto k) = some (errorProto r k)

def Linked (r : Realm) (h : Heap) (k : ErrorKind) : Prop :=
  h.objects (r.errorConstructor k) = some (linkedCtor r k) ∧
  h.objects (r.errorProto k) = some (linkedProto r k)

def DisjointErrors (r : Realm) (k l : ErrorKind) : Prop :=
  r.errorConstructor l ≠ r.errorConstructor k ∧ r.errorConstructor l ≠ r.errorProto k ∧
  r.errorProto l ≠ r.errorConstructor k ∧ r.errorProto l ≠ r.errorProto k

theorem link_outside (r : Realm) (h : Heap) (k : ErrorKind) (o : ObjectId)
    (c : o ≠ r.errorConstructor k) (p : o ≠ r.errorProto k) :
    (link r h k).objects o = h.objects o := by
  simp only [link,Heap.get_other _ _ _ _ c,Heap.get_other _ _ _ _ p]

theorem linked_outside (r : Realm) (h : Heap) (ks : List ErrorKind) (o : ObjectId)
    (outside : ∀ k ∈ ks, o ≠ r.errorConstructor k ∧ o ≠ r.errorProto k) :
    (linked r h ks).objects o = h.objects o := by
  induction ks generalizing h with
  | nil => rfl
  | cons k ks ih =>
    change (linked r (link r h k) ks).objects o = _
    obtain ⟨c,p⟩ := outside k (.head _)
    rw [ih _ (fun l m => outside l (.tail _ m)),link_outside r h k o c p]

theorem linked_inside (r : Realm) (h : Heap) (ks : List ErrorKind)
    (apart : ks.Pairwise (DisjointErrors r)) (sep : ∀ k ∈ ks, r.errorProto k ≠ r.errorConstructor k)
    (k : ErrorKind) (mem : k ∈ ks) : Linked r (linked r h ks) k := by
  induction ks generalizing h with
  | nil => contradiction
  | cons l ks ih =>
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp apart
    change Linked r (linked r (link r h l) ks) k
    rcases List.mem_cons.mp mem with eq | later
    · subst l
      have ne := (sep k (.head _)).symm
      unfold Linked
      rw [linked_outside r _ _ _ (fun l m => ⟨(diff l m).1.symm,(diff l m).2.2.1.symm⟩),
        linked_outside r _ _ _ (fun l m => ⟨(diff l m).2.1.symm,(diff l m).2.2.2.symm⟩)]
      simp only [link,Heap.get_other _ _ _ _ ne,Heap.get_set,and_self]
    · exact ih _ rest (fun l m => sep l (.tail _ m)) later

theorem link_success (r : Realm) (h : Heap) (ks : List ErrorKind)
    (apart : ks.Pairwise (DisjointErrors r)) (sep : ∀ k ∈ ks, r.errorProto k ≠ r.errorConstructor k)
    (ready : ∀ k ∈ ks, Prepared r h k) :
    Runs (stageDispatch r) h (linkErrors r ks) (linked r h ks) (.ok ()) := by
  induction ks generalizing h with
  | nil => exact .done
  | cons k ks ih =>
    obtain ⟨diff,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨ctor,proto⟩ := ready k (.head _)
    let a := r.errorConstructor k
    let b := r.errorProto k
    let h₁ := h.set a (linkedCtor r k)
    let h₂ := h₁.set b (withConstructor r k)
    let h₃ := h₂.set b (withMessage r k)
    have one : h₁.objects b = some (errorProto r k) :=
      (Heap.get_other h _ _ _ (sep k (.head _))).trans proto
    have two : h₂.objects b = some (withConstructor r k) := h₁.get_set _ _
    have three : h₃.objects b = some (withMessage r k) := h₂.get_set _ _
    simp only [linkErrors,List.forIn_cons]
    refine .step (.invoke ctor (body := saveChange a (errorCtor r k) (true,(linkedCtor r k).base))
      rfl (.step (.write ctor) .done)) ?_
    refine .step (.invoke one (body := saveChange b (errorProto r k) (true,(withConstructor r k).base))
      rfl (.step (.write one) .done)) ?_
    refine .step (.invoke two (body := saveChange b (withConstructor r k) (true,(withMessage r k).base))
      rfl (.step (.write two) .done)) ?_
    refine .step (.invoke three (body := saveChange b (withMessage r k) (true,(linkedProto r k).base))
      rfl (.step (.write three) .done)) ?_
    refine ih (link r h k) rest (fun l m => sep l (.tail _ m)) ?_
    intro l m
    obtain ⟨c,d,p,q⟩ := diff l m
    unfold Prepared
    rw [link_outside _ _ _ _ c d,link_outside _ _ _ _ p q]
    exact ready l (.tail _ m)

theorem disjoint_of_distinct (r : Realm) (ks : List ErrorKind)
    (nodup : ((ks.flatMap (errors r)).map Entry.id).Nodup) :
    ks.Pairwise (DisjointErrors r) ∧ ∀ k ∈ ks, r.errorProto k ≠ r.errorConstructor k := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    change (r.errorConstructor k :: r.errorProto k :: (ks.flatMap (errors r)).map Entry.id).Nodup at nodup
    obtain ⟨ctor,rest⟩ := List.nodup_cons.mp nodup
    obtain ⟨proto,uniq⟩ := List.nodup_cons.mp rest
    obtain ⟨pair,sep⟩ := ih uniq
    constructor
    · refine List.pairwise_cons.mpr ⟨?_,pair⟩
      intro l m
      have left : r.errorConstructor l ∈ (ks.flatMap (errors r)).map Entry.id :=
        List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨l,m,.head _⟩,rfl⟩
      have right : r.errorProto l ∈ (ks.flatMap (errors r)).map Entry.id :=
        List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨l,m,.tail _ (.head _)⟩,rfl⟩
      exact ⟨fun eq => ctor (.tail _ (eq ▸ left)),fun eq => proto (eq ▸ left),
        fun eq => ctor (.tail _ (eq ▸ right)),fun eq => proto (eq ▸ right)⟩
    · intro l m
      rcases List.mem_cons.mp m with eq|later
      · subst l; exact fun eq => ctor (List.mem_cons.mpr (.inl eq.symm))
      · exact sep _ later

theorem error_distinct (p : Policies) (base : Nat) :
    let r := realm p base
    errorKinds.Pairwise (DisjointErrors r) ∧
      ∀ k ∈ errorKinds, r.errorProto k ≠ r.errorConstructor k := by
  apply disjoint_of_distinct
  have d := distinct p base
  rw [initial,List.map_append] at d
  exact (List.nodup_append.mp d).2.1

theorem error_prepared (p : Policies) (base : Nat) (h : Heap) :
    let r := realm p base
    ∀ k ∈ errorKinds, Prepared r (build r h (initial r)) k := by
  intro r k mem
  have family : ∀ e ∈ errors r k, e ∈ initial r := by
    intro e m
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,mem,m⟩)
  exact ⟨inside _ _ _ (distinct p base) _ (family _ (.head _)),
    inside _ _ _ (distinct p base) _ (family _ (.tail _ (.head _)))⟩

/-- Fresh method tables on ordinary objects, Object.prototype, and built-in
functions all use the ordinary DefineOwnProperty operation. -/
def OrdinaryTarget (c : Cell) : Prop :=
  c.base.extensible = true ∧
  (((c.flavor = .ordinary ∨ c.flavor = .immutablePrototype) ∧ c.typedArray = none) ∨
    ∃ op, c.flavor = .builtin op)

theorem add_data (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (k : Key) (v : Value)
    (w cfg : Bool) (atTarget : h.objects o = some c) (norm : OrdinaryTarget c)
    (empty : c.base.own k = none) :
    Runs (stageDispatch r) h (installData o k v w cfg)
      (h.set o (data c k v w cfg)) (.ok ()) := by
  refine .step (.invoke atTarget (body := saveChange o c (true,(data c k v w cfg).base)) ?_
    (.step (.write atTarget) .done)) .done
  obtain ⟨ext,⟨flavor,plain⟩|⟨op,flavor⟩⟩ := norm
  · cases flavor with
    | inl eq | inr eq =>
      simp only [stageDispatch,ecmaDispatch,runtimeDispatch,eq,plain,objectDispatch,Option.isSome_none,Bool.false_eq_true,
        ↓reduceIte,immutableBody,ordinaryBody,Ordinary.defineOwnProperty,empty,Descriptor.validate,ext]
      rfl
  · simp only [stageDispatch,ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody,Ordinary.defineOwnProperty,
      empty,Descriptor.validate,ext]
    rfl

abbrev MethodRow := JSString × Nat × Builtin

def addMethod (c : Cell) (i : Nat) (name : JSString) : Cell :=
  data c (.str name) (.object ⟨i⟩)

def methodsCell (c : Cell) (i : Nat) : List MethodRow → Cell
  | [] => c
  | (name,_,_) :: ms => methodsCell (addMethod c i name) (i + 1) ms

def methodWrites (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (i : Nat) :
    List MethodRow → Heap
  | [] => h
  | (name,n,op) :: ms =>
    let created := initialized h r ⟨i⟩ op r.functionProto n name name
    let target := addMethod c i name
    methodWrites r (created.set o target) o target (i + 1) ms

def Unused (h : Heap) (i count : Nat) : Prop :=
  ∀ j, i ≤ j → j < i + count → h.objects ⟨j⟩ = none

theorem methods_success (r : Realm) (h : Heap) (o : ObjectId) (c : Cell)
    (i : Nat) (ms : List MethodRow) (atTarget : h.objects o = some c)
    (norm : OrdinaryTarget c) (unique : (ms.map Prod.fst).Nodup)
    (empty : ∀ m ∈ ms, c.base.own (.str m.1) = none) (space : Unused h i ms.length) :
    Runs (stageDispatch r) h (installMethods r o ms) (methodWrites r h o c i ms) (.ok ()) := by
  induction ms generalizing h c i with
  | nil => exact .done
  | cons m ms ih =>
    obtain ⟨name,n,op⟩ := m
    let f : ObjectId := ⟨i⟩
    let h₁ := initialized h r f op r.functionProto n name name
    let d := addMethod c i name
    let h₂ := h₁.set o d
    have fresh : h.objects f = none := space i (by omega) (by simp)
    have diff : o ≠ f := by intro eq; rw [eq,fresh] at atTarget; contradiction
    have live : h₁.objects o = some c := by
      simp only [h₁,initialized,Heap.get_other _ _ _ _ diff,atTarget]
    have created : Runs (stageDispatch r) h (createBuiltinFunction r op n (.str name))
        h₁ (.ok f) :=
      unnamed_function r h f op r.functionProto n name fresh
    have added : Runs (stageDispatch r) h₁ (installData o (.str name) (.object f)) h₂ (.ok ()) :=
      add_data _ _ _ _ _ _ _ _ live norm (empty _ (.head _))
    have step : installMethods r o ((name,n,op) :: ms) =
        Program.bind (createBuiltinFunction r op n (.str name)) (fun fn =>
          Program.bind (installData o (.str name) (.object fn)) (fun _ => installMethods r o ms)) := by
      have pure_bind {α β : Type} (a : α) (k : α → Program β) : Program.bind (pure a) k = k a := rfl
      simp only [installMethods,List.forIn_cons,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,
        Program.bind_assoc,pure_bind]
    rw [step]
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp unique
    refine Runs.bind_normal created (Runs.bind_normal added
      (ih h₂ d (i+1) (Heap.get_set _ _ _) norm rest ?_ ?_))
    · intro m mem
      have ne : Key.str m.1 ≠ .str name := by
        intro eq
        exact apart (List.mem_map.mpr ⟨m,mem,Key.str.inj eq⟩)
      simp only [d,addMethod,data,Ordinary.put,ne,↓reduceIte,empty _ (.tail _ mem)]
    · intro j l u
      have free : h.objects ⟨j⟩ = none := space _ (by omega) (by simp only [List.length_cons]; omega)
      have diff₁ : (⟨j⟩ : ObjectId) ≠ f := fun eq => (by omega : j ≠ i) (ObjectId.mk.inj eq)
      have diff₂ : (⟨j⟩ : ObjectId) ≠ o := by intro eq; rw [eq,atTarget] at free; contradiction
      simp only [h₂,h₁,initialized,Heap.get_other _ _ _ _ diff₁,Heap.get_other _ _ _ _ diff₂,free]

theorem methods_target (r : Realm) (h : Heap) (o : ObjectId) (c : Cell)
    (i : Nat) (ms : List MethodRow) (live : h.objects o = some c) :
    (methodWrites r h o c i ms).objects o = some (methodsCell c i ms) := by
  induction ms generalizing h c i with
  | nil => exact live
  | cons m ms ih => exact ih _ _ _ (Heap.get_set _ _ _)

theorem methods_outside (r : Realm) (h : Heap) (o : ObjectId) (c : Cell)
    (i : Nat) (ms : List MethodRow) (j : ObjectId) (diff : j ≠ o)
    (away : j.id < i ∨ i + ms.length ≤ j.id) :
    (methodWrites r h o c i ms).objects j = h.objects j := by
  induction ms generalizing h c i with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨name,n,op⟩ := m
    simp only [List.length_cons] at away
    have ne : j ≠ ⟨i⟩ := by intro eq; rw [eq] at away; dsimp at away; omega
    rw [methodWrites,ih _ _ _ (by omega)]
    simp only [initialized,Heap.get_other _ _ _ _ diff,Heap.get_other _ _ _ _ ne]

theorem methods_property_outside (c : Cell) (i : Nat) (ms : List MethodRow) (name : JSString)
    (absent : name ∉ ms.map Prod.fst) :
    (methodsCell c i ms).base.own (.str name) = c.base.own (.str name) := by
  induction ms generalizing c i with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨other,n,op⟩ := m
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    have ne : Key.str name ≠ .str other := fun eq => absent.1 (Key.str.inj eq)
    rw [methodsCell,ih _ _ absent.2]
    simp only [addMethod,data,Ordinary.put,ne,↓reduceIte]

/-- Both ends of every property-to-function edge after running any
non-repeating method table with the requested allocation interval. -/
theorem methods_observed (r : Realm) (h : Heap) (o : ObjectId) (c : Cell) (i : Nat)
    (ms : List MethodRow) (unique : (ms.map Prod.fst).Nodup) (low : o.id < i)
    (k : Nat) (name : JSString) (n : Nat) (op : Builtin) (atIndex : ms[k]? = some (name,n,op)) :
    (methodsCell c i ms).base.own (.str name) =
        some ⟨.data (.object ⟨i+k⟩) true,false,true⟩ ∧
    (methodWrites r h o c i ms).objects ⟨i+k⟩ =
        some (builtFunction r op r.functionProto n name name) := by
  induction ms generalizing h c i k with
  | nil => simp at atIndex
  | cons m ms ih =>
    obtain ⟨other,l,code⟩ := m
    obtain ⟨apart,rest⟩ := List.nodup_cons.mp unique
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at atIndex
      obtain ⟨rfl,rfl,rfl⟩ := atIndex
      have ne : (⟨i⟩ : ObjectId) ≠ o := by intro eq; rw [← eq] at low; exact Nat.lt_irrefl _ low
      rw [Nat.add_zero,methodsCell,methods_property_outside _ _ _ _ apart,methodWrites,
        methods_outside _ _ _ _ _ _ _ ne (Or.inl (Nat.lt_succ_self _)),Heap.get_other _ _ _ _ ne]
      exact ⟨by simp [addMethod,data,Ordinary.put],Heap.get_set _ _ _⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at atIndex
      rw [methodsCell,methodWrites,show i + (k+1) = i + 1 + k by omega]
      exact ih _ _ _ rest (by omega) _ atIndex

def errorStatics : List MethodRow := [(lit "isError",1,.errorIsError)]
def errorMethods : List MethodRow := [(lit "toString",0,.errorString)]

def withStatic (r : Realm) (h : Heap) (i : Nat) : Heap :=
  methodWrites r h (r.errorConstructor .base) (linkedCtor r .base) i errorStatics

def withMethods (r : Realm) (h : Heap) (i : Nat) : Heap :=
  methodWrites r (withStatic r h i) (r.errorProto .base) (linkedProto r .base) (i+1) errorMethods

theorem error_methods_success (r : Realm) (h : Heap) (i : Nat)
    (before : Linked r h .base) (sep : r.errorProto .base ≠ r.errorConstructor .base)
    (low : (r.errorProto .base).id < i ∧ (r.errorConstructor .base).id < i) (space : Unused h i 2) :
    Runs (stageDispatch r) h
      (Program.bind (installMethods r (r.errorConstructor .base) errorStatics)
        (fun _ => installMethods r (r.errorProto .base) errorMethods)) (withMethods r h i) (.ok ()) := by
  have staticRun := methods_success r h (r.errorConstructor .base) (linkedCtor r .base) i
    errorStatics before.1 ⟨rfl,.inr ⟨.errorCtor .base,rfl⟩⟩ (by simp [errorStatics])
    (by intro m mem; obtain rfl := List.mem_singleton.mp mem; rfl)
    (by intro j l u; exact space _ l (Nat.lt_trans u (Nat.lt_succ_self (i + 1))))
  have proto : (withStatic r h i).objects (r.errorProto .base) = some (linkedProto r .base) :=
    (methods_outside _ _ _ _ _ _ _ sep (.inl low.1)).trans before.2
  refine Runs.bind_normal staticRun (methods_success r (withStatic r h i) _ (linkedProto r .base)
    (i+1) errorMethods proto ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩ (by simp [errorMethods]) ?_ ?_)
  · intro m mem; obtain rfl := List.mem_singleton.mp mem; rfl
  · intro j l u
    have ne : (⟨j⟩ : ObjectId) ≠ r.errorConstructor .base := by
      intro eq
      have := low.2
      rw [← eq] at this
      dsimp at this
      omega
    exact (methods_outside _ _ _ _ _ _ _ ne (.inr l)).trans (space _ (by omega) u)

theorem errors_split (r : Realm) :
    installErrors r =
      Program.bind (linkErrors r errorKinds) (fun _ =>
        Program.bind (installMethods r (r.errorConstructor .base) errorStatics)
          (fun _ => installMethods r (r.errorProto .base) errorMethods)) := by
  have pure_bind {α β : Type} (a : α) (k : α → Program β) : Program.bind (pure a) k = k a := rfl
  simp only [installErrors,linkErrors,errorStatics,errorMethods,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc,pure_bind]

def preparedErrors (r : Realm) (h : Heap) : Heap :=
  linked r (build r h (initial r)) errorKinds

theorem above (p : Policies) (base : Nat) (o : ObjectId) (high : base + 129 ≤ o.id) :
    o ∉ (initial (realm p base)).map Entry.id := by
  rw [ids]
  intro mem
  obtain ⟨n,m,eq⟩ := List.mem_map.mp mem
  have small : ∀ n ∈ offsets, n < 129 := by decide +kernel
  have := small n m
  rw [← eq] at high
  dsimp at high
  omega

theorem prepared_outside (p : Policies) (base : Nat) (h : Heap) (o : ObjectId)
    (absent : o ∉ (initial (realm p base)).map Entry.id) :
    (preparedErrors (realm p base) h).objects o = h.objects o := by
  unfold preparedErrors
  refine (linked_outside _ _ _ _ ?_).trans (outside _ _ _ absent)
  intro k m
  have family : ∀ e ∈ errors (realm p base) k, e ∈ initial (realm p base) := by
    intro e mem
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,m,mem⟩)
  exact ⟨fun eq => absent (List.mem_map.mpr ⟨_,family _ (.head _),eq.symm⟩),
    fun eq => absent (List.mem_map.mpr ⟨_,family _ (.tail _ (.head _)),eq.symm⟩)⟩

theorem prepared_links (p : Policies) (base : Nat) (h : Heap) :
    let r := realm p base
    ∀ k ∈ errorKinds, Linked r (preparedErrors r h) k :=
  linked_inside _ _ _ (error_distinct p base).1 (error_distinct p base).2

def firstFree (base : Nat) := base + 1000

def throughErrors (r : Realm) (h : Heap) (i : Nat) : Heap :=
  withMethods r (preparedErrors r h) i

theorem errors_success (p : Policies) (base : Nat) (h : Heap) (i : Nat)
    (high : base + 129 ≤ i) (space : Unused h i 2) :
    let r := realm p base
    Runs (stageDispatch r) (build r h (initial r))
      (installErrors r) (throughErrors r h i) (.ok ()) := by
  intro r
  rw [errors_split]
  obtain ⟨apart,sep⟩ := error_distinct p base
  refine Runs.bind_normal (link_success _ _ _ apart sep (error_prepared p base h))
    (error_methods_success r (preparedErrors r h) i (prepared_links p base h _ (.head _))
      (sep _ (.head _)) ?_ ?_)
  · change base + 103 < i ∧ base + 23 < i
    omega
  · intro j l u
    exact (prepared_outside p base h _ (above p base ⟨j⟩ (Nat.le_trans high l))).trans
      (space _ l u)

theorem through_outside (p : Policies) (base : Nat) (h : Heap) (i : Nat) (o : ObjectId)
    (absent : o ∉ (initial (realm p base)).map Entry.id) (away : o.id < i ∨ i + 2 ≤ o.id) :
    (throughErrors (realm p base) h i).objects o = h.objects o := by
  let r := realm p base
  have diff : o ≠ r.errorConstructor .base ∧ o ≠ r.errorProto .base := by
    have family : ∀ e ∈ errors r .base, e ∈ initial r := by
      intro e mem
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨.base,.head _,mem⟩)
    exact ⟨fun eq => absent (List.mem_map.mpr ⟨_,family _ (.head _),eq.symm⟩),
      fun eq => absent (List.mem_map.mpr ⟨_,family _ (.tail _ (.head _)),eq.symm⟩)⟩
  unfold throughErrors withMethods withStatic
  rw [methods_outside _ _ _ _ _ _ _ diff.2 (by change o.id < i + 1 ∨ i+2 ≤ o.id; omega),
    methods_outside _ _ _ _ _ _ _ diff.1 (by change o.id < i ∨ i+1 ≤ o.id; omega)]
  exact prepared_outside _ _ _ _ absent

end Ecma262.Runtime.RealmStages
