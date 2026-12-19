module

public import Ecma262.Runtime.RealmAudit
public import Ecma262.Runtime.RegExpInstances

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseAudit
open RealmLayout RealmStages StandardObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- The addresses in the table are relative to the fresh anonymous
functions at this stage. Named intrinsics can occupy any earlier slots. -/
def constructor (r : Realm) : Cell :=
  builtFunction r .promiseCtor r.functionProto 1 (lit "Promise") (lit "Promise")

def prototype (r : Realm) : Cell := {base := Ordinary.create (some r.objectProto)}

def linked (r : Realm) (i : Nat) : Cell :=
  let c := addMethod (addMethod (addMethod (constructor r) i (lit "all"))
    (i+1) (lit "allSettled")) (i+2) (lit "any")
  let c := data c (key "prototype") (.object r.promiseProto) false false
  let c := addMethod (addMethod (addMethod c (i+3) (lit "race")) (i+4) (lit "reject"))
    (i+5) (lit "resolve")
  let c := addMethod (addMethod c (i+6) (lit "try")) (i+7) (lit "withResolvers")
  accessorCell c (.sym r.speciesSymbol) ⟨i+8⟩ none

def inherited (r : Realm) (i : Nat) : Cell :=
  let p := data (addMethod (prototype r) (i+9) (lit "catch"))
    (key "constructor") (.object r.promiseConstructor)
  let p := addMethod (addMethod p (i+10) (lit "finally")) (i+11) (lit "then")
  data p (.sym r.tagSymbol) (.string (lit "Promise")) false true

def functions (i : Nat) : List (Nat × MethodRow) :=
  [(i+11,lit "then",2,.promiseMethod .thenDo),
   (i+10,lit "finally",1,.promiseMethod .finallyDo),
   (i+9,lit "catch",1,.promiseMethod .catchError),
   (i+8,lit "get [Symbol.species]",0,.species),
   (i+7,lit "withResolvers",0,.promiseMethod .withResolvers),
   (i+6,lit "try",1,.promiseMethod .tryCall),
   (i+5,lit "resolve",1,.promiseMethod .resolve),
   (i+4,lit "reject",1,.promiseMethod .reject),
   (i+3,lit "race",1,.promiseCombine .race),
   (i+2,lit "any",1,.promiseCombine .any),
   (i+1,lit "allSettled",1,.promiseCombine .allSettled),
   (i,lit "all",1,.promiseCombine .all)]

def Present (r : Realm) (h : Heap) (fs : List (Nat × MethodRow)) :=
  ∀ j name n op, (j,name,n,op) ∈ fs →
    h.objects ⟨j⟩ = some (builtFunction r op r.functionProto n name name)

structure Installed (r : Realm) (h : Heap) (i : Nat) : Prop where
  ctor : h.objects r.promiseConstructor = some (linked r i)
  proto : h.objects r.promiseProto = some (inherited r i)
  methods : Present r h (functions i)

variable {r : Realm} {c p : Cell} {h : Heap} {i : Nat} {fs : List (Nat × MethodRow)}

private structure StateAt (r : Realm) (h : Heap) (i : Nat) (c p : Cell)
    (fs : List (Nat × MethodRow)) : Prop where
  separate : r.promiseConstructor ≠ r.promiseProto
  lower : r.promiseConstructor.id < i ∧ r.promiseProto.id < i
  ctor : h.objects r.promiseConstructor = some c
  proto : h.objects r.promiseProto = some p
  methods : Present r h fs
  range : ∀ j row, (j,row) ∈ fs → r.promiseConstructor.id < j ∧ r.promiseProto.id < j ∧ j < i

private theorem StateAt.create (s : StateAt r h i c p fs) (name : JSString) (n : Nat) (op : Builtin) :
    StateAt r (initialized h r ⟨i⟩ op r.functionProto n name name) (i+1) c p
      ((i,name,n,op)::fs) := by
  have other (o : ObjectId) (lo : o.id < i) :
      (initialized h r ⟨i⟩ op r.functionProto n name name).objects o = h.objects o := by
    have ne : o ≠ ⟨i⟩ := fun eq => Nat.ne_of_lt lo (congrArg ObjectId.id eq)
    simp only [initialized,Heap.get_other _ _ _ _ ne]
  refine ⟨s.separate,⟨Nat.lt_succ_of_lt s.lower.1,Nat.lt_succ_of_lt s.lower.2⟩,
    (other _ s.lower.1).trans s.ctor,(other _ s.lower.2).trans s.proto,?_,?_⟩
  · intro j a k code mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq; exact Heap.get_set _ _ _
    · exact (other ⟨j⟩ (s.range j _ tail).2.2).trans (s.methods _ _ _ _ tail)
  · intro j row mem
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq; exact ⟨s.lower.1,s.lower.2,Nat.lt_succ_self _⟩
    · obtain ⟨x,y,z⟩ := s.range _ _ tail
      exact ⟨x,y,Nat.lt_succ_of_lt z⟩

private def side (b : Bool) (x y : α) : α := if b then y else x

private theorem StateAt.modify (s : StateAt r h i c p fs) (b : Bool) (d : Cell) :
    StateAt r (h.set (side b r.promiseConstructor r.promiseProto) d) i
      (side b d c) (side b p d) fs := by
  refine ⟨s.separate,s.lower,?_,?_,?_,s.range⟩
  · cases b
    · exact Heap.get_set _ _ _
    · exact (Heap.get_other _ _ _ _ s.separate).trans s.ctor
  · cases b
    · exact (Heap.get_other _ _ _ _ s.separate.symm).trans s.proto
    · exact Heap.get_set _ _ _
  · intro j a k code mem
    obtain ⟨x,y,_⟩ := s.range _ _ mem
    have ne : (⟨j⟩ : ObjectId) ≠ side b r.promiseConstructor r.promiseProto := by
      intro eq
      cases b
      · exact Nat.ne_of_lt x (congrArg ObjectId.id eq.symm)
      · exact Nat.ne_of_lt y (congrArg ObjectId.id eq.symm)
    exact (Heap.get_other _ _ _ _ ne).trans (s.methods _ _ _ _ mem)

private theorem StateAt.locate (s : StateAt r h i c p fs) (b : Bool) :
    h.objects (side b r.promiseConstructor r.promiseProto) = some (side b c p) := by
  cases b
  · exact s.ctor
  · exact s.proto

private def Finish (r : Realm) (start i : Nat) (c p : Cell) (fs : List (Nat × MethodRow))
    (steps : List Step) : Prop :=
  ∀ h, StateAt r h i c p fs →
    ∃ t, checkAll r ⟨h,i⟩ steps = some t ∧ Installed r t.heap start ∧ t.next = start+12

variable {start : Nat} {steps : List Step}

private theorem put (b : Bool) (k : Key) (v : Value) (w cfg : Bool)
    (ordinary : ordinaryTarget (side b c p) = true)
    (free : (side b c p).base.own k = none)
    (next : let d := data (side b c p) k v w cfg
            Finish r start i (side b d c) (side b p d) fs steps) :
    Finish r start i c p fs (.put (side b r.promiseConstructor r.promiseProto) k v w cfg :: steps) := by
  intro h s
  rw [checkAll]
  simp only [check,State.write,s.locate,ordinary,free,Bool.true_or,Option.isNone_none,
    Bool.and_self,ite_true,Option.bind_some]
  exact next _ (s.modify b _)

private theorem fn (b : Bool) (name : JSString) (n : Nat) (op : Builtin)
    (ordinary : ordinaryTarget (side b c p) = true)
    (free : (side b c p).base.own (.str name) = none)
    (next : let d := addMethod (side b c p) i name
            Finish r start (i+1) (side b d c) (side b p d) ((i,name,n,op)::fs) steps) :
    Finish r start i c p fs
      (.method (side b r.promiseConstructor r.promiseProto) (.str name) name n op :: steps) := by
  intro h s
  have fresh := s.create name n op
  rw [checkAll]
  simp only [check,State.write,fresh.locate,ordinary,free,Bool.true_or,Option.isNone_none,
    Bool.and_self,ite_true,Option.bind_some]
  exact next _ (fresh.modify b _)

private theorem species
    (ordinary : ordinaryTarget c = true) (free : c.base.own (.sym r.speciesSymbol) = none)
    (next : Finish r start (i+1) (accessorCell c (.sym r.speciesSymbol) ⟨i⟩ none) p
      ((i,lit "get [Symbol.species]",0,.species)::fs) steps) :
    Finish r start i c p fs
      (.accessor r.promiseConstructor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species :: steps) := by
  intro h s
  have fresh := s.create (lit "get [Symbol.species]") 0 .species
  rw [checkAll]
  have step : check r ⟨h,i⟩ (.accessor r.promiseConstructor (.sym r.speciesSymbol)
      (lit "[Symbol.species]") .species) =
      State.setAccessor ⟨initialized h r ⟨i⟩ .species r.functionProto 0
      (lit "get [Symbol.species]") (lit "get [Symbol.species]"),i+1⟩
      r.promiseConstructor (.sym r.speciesSymbol) ⟨i⟩ none := rfl
  simp only [step,State.setAccessor,fresh.ctor,ordinary,free,Option.isNone_none,
    Bool.and_self,ite_true,Option.bind_some]
  exact next _ (fresh.modify false _)

private theorem finish (r : Realm) (i : Nat) :
    Finish r i i (constructor r) (prototype r) [] ((promiseSteps r).drop 2) := by
  refine fn false (lit "all") 1 (.promiseCombine .all) rfl rfl ?_
  refine fn false (lit "allSettled") 1 (.promiseCombine .allSettled) rfl rfl ?_
  refine fn false (lit "any") 1 (.promiseCombine .any) rfl rfl ?_
  refine put false (key "prototype") (.object r.promiseProto) false false rfl rfl ?_
  refine fn false (lit "race") 1 (.promiseCombine .race) rfl rfl ?_
  refine fn false (lit "reject") 1 (.promiseMethod .reject) rfl rfl ?_
  refine fn false (lit "resolve") 1 (.promiseMethod .resolve) rfl rfl ?_
  refine fn false (lit "try") 1 (.promiseMethod .tryCall) rfl rfl ?_
  refine fn false (lit "withResolvers") 0 (.promiseMethod .withResolvers) rfl rfl ?_
  refine species rfl rfl ?_
  refine fn true (lit "catch") 1 (.promiseMethod .catchError) rfl rfl ?_
  refine put true (key "constructor") (.object r.promiseConstructor) true true rfl rfl ?_
  refine fn true (lit "finally") 1 (.promiseMethod .finallyDo) rfl rfl ?_
  refine fn true (lit "then") 2 (.promiseMethod .thenDo) rfl rfl ?_
  refine put true (.sym r.tagSymbol) (.string (lit "Promise")) false true rfl rfl ?_
  intro _ h s
  exact ⟨⟨h,i+12⟩,rfl,⟨s.ctor,s.proto,s.methods⟩,rfl⟩

/-- Arbitrary heaps and anonymous address ranges. Each check is an actual
step of the installer, so the certificate also yields a runtime execution. -/
theorem install (apart : r.promiseConstructor ≠ r.promiseProto)
    (low : r.promiseConstructor.id < i ∧ r.promiseProto.id < i)
    (ctor : h.objects r.promiseConstructor = none) (proto : h.objects r.promiseProto = none)
    (clear : Clear ⟨h,i⟩) :
    ∃ t, checkAll r ⟨h,i⟩ (promiseSteps r) = some t ∧ t.next = i+12 ∧
      Runs (stageDispatch r) h (installPromise r) t.heap (.ok ()) ∧ Installed r t.heap i := by
  let first := initialized h r r.promiseConstructor .promiseCtor r.functionProto 1
    (lit "Promise") (lit "Promise")
  have fresh : first.objects r.promiseProto = none := by
    simp only [first,initialized,Heap.get_other _ _ _ _ apart.symm,proto]
  have ready : StateAt r (first.set r.promiseProto (prototype r)) i (constructor r)
      (prototype r) [] := by
    exact ⟨apart,low,(Heap.get_other _ _ _ _ apart).trans (Heap.get_set _ _ _),
      Heap.get_set _ _ _,by intro _ _ _ _ x; contradiction,by intro _ _ x; contradiction⟩
  obtain ⟨t,pass,result,endIdx⟩ := finish r i _ ready
  have one : check r ⟨h,i⟩ (.allocate (.function r.promiseConstructor .promiseCtor
      r.functionProto 1 (lit "Promise"))) = some ⟨first,i⟩ := by
    simp only [check,Entry.id,ctor,Option.isNone_none,Bool.true_and,decide_eq_true_eq,low.1,ite_true]
    rfl
  have two : check r ⟨first,i⟩ (.allocate (.object r.promiseProto (prototype r))) =
      some ⟨first.set r.promiseProto (prototype r),i⟩ := by
    simp only [check,Entry.id,fresh,Option.isNone_none,Bool.true_and,decide_eq_true_eq,low.2,ite_true]
    rfl
  have ok : checkAll r ⟨h,i⟩ (promiseSteps r) = some t := by
    change checkAll r ⟨h,i⟩ (.allocate (.function r.promiseConstructor .promiseCtor
      r.functionProto 1 (lit "Promise")) :: .allocate (.object r.promiseProto (prototype r)) ::
      (promiseSteps r).drop 2) = some t
    rw [checkAll,one,Option.bind_some,checkAll,two,Option.bind_some]
    exact pass
  refine ⟨t,ok,endIdx,?_,result⟩
  rw [←promise_eq]
  exact checkAll_sound _ _ _ _ clear ok

theorem install_layout (p : Policies) (base : Nat) (high : base + 129 ≤ i)
    (ctor : h.objects (realm p base).promiseConstructor = none)
    (proto : h.objects (realm p base).promiseProto = none) (clear : Clear ⟨h,i⟩) :
    let r := realm p base
    ∃ t, checkAll r ⟨h,i⟩ (promiseSteps r) = some t ∧ t.next = i+12 ∧
      Runs (stageDispatch r) h (installPromise r) t.heap (.ok ()) ∧ Installed r t.heap i := by
  intro r
  refine install ?_ ⟨?_,?_⟩ ctor proto clear
  · intro eq
    cases slot_injective p base (a := .intrinsic .Promise) (b := .extra .promiseProto) eq
  · exact Nat.lt_of_lt_of_le (assigned p base (.intrinsic .Promise)).2 high
  · exact Nat.lt_of_lt_of_le (assigned p base (.extra .promiseProto)).2 high

end Ecma262.Runtime.PromiseAudit
