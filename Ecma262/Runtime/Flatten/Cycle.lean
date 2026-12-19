module

public import Ecma262.Runtime.DestructuringAudit.Fresh.Definition
public import Ecma262.Runtime.Flatten.Public
public import Ecma262.Runtime.Flatten.Bounds

@[expose] public section

namespace Ecma262.Runtime.Flatten
open ArrayFn TemplateAudit ProxyAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {initial r : Realm} {h final : Heap} {c : Cell} {o target : ObjectId}
  {host : Host} {opts : ScriptSyntax.Options} {policy : Option Sort.Policy} {n : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An ordinary self-reference is sufficient. The rest of the heap and
the target object can be arbitrary. -/
structure Self (h : Heap) (o : ObjectId) : Prop where
  array : ∃ c, h.objects o = some c ∧ c.flavor = .array ∧ c.typedArray = none ∧
    c.base.own (key "0") = some ⟨.data (.object o) true,true,true⟩ ∧
    c.base.own lengthKey = some ⟨.data (.number .one) true,false,false⟩

theorem Self.inspect (self : Self h o) (r : Realm) (d : Depth) (positive : d.step = some next) :
    Exact dispatch h (visit r target (nested o 1 d) n)
      h (.descend o 1 next) := by
  obtain ⟨a,found,tag,bare,first,count⟩ := self.array
  obtain ⟨k,zero,atZero⟩ := key_at dispatch h (i := 0) (by decide)
  rw [ArrayInstances.index_unique zero (by decide +kernel : Ordinary.arrayIndex (key "0") = some 0)] at atZero
  have own : Exact dispatch h (invoke o (.own (key "0"))) h
      (some ⟨.data (.object o) true,true,true⟩) := by
    intro z out
    rw [StringInstances.invoke_iff found (p := .done (some ⟨.data (.object o) true,true,true⟩)) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,tag,bare,arrayBody,ordinaryBody,first])]
    exact ArrayInstances.done_iff
  have has : Exact dispatch h (hasProperty o (key "0")) h true := by
    intro z out
    rw [hasProperty,StringInstances.invoke_iff found (p := ordinaryHas o (key "0")) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,tag,bare,arrayBody,ordinaryBody])]
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,Program.bind_assoc,exact_bind own]
    exact ArrayInstances.done_iff
  have read : Exact dispatch h (get o (key "0")) h (.object o) := by
    apply exact_data found _ first
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,tag,bare,arrayBody,ordinaryBody]
  have length : Exact dispatch h (get o lengthKey) h (.number .one) := by
    apply exact_data found _ count
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,tag,bare,arrayBody,ordinaryBody]
  have arr : Exact dispatch h (isArray (.object o)) h true := by
    intro z out
    rw [isArray,StringInstances.invoke_iff found (p := .done true) (by
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,tag,bare,arrayBody])]
    exact ArrayInstances.done_iff
  intro z out
  simp only [visit,nested,Bind.bind,exact_bind atZero,exact_bind has,ite_true,exact_bind read]
  have reduce {α β : Type} (x : α) (k : α → Program β) : Program.bind (pure x) k = k x := rfl
  simp only [reduce,positive,exact_bind arr,ite_true,lengthOfArrayLike,Bind.bind,Program.bind_assoc,exact_bind length]
  have integer : toIntegerOrInfinity r.options (.number .one) = .done (.finite 1) := by
    exact congrArg (fun z => Eval.done (Extended.finite z)) (by decide +kernel : Number.one.intForBits = 1)
  have clipped : toLength r.options (.number .one) = .done (Number.ofInt 1) := by rw [toLength,integer]; rfl
  rw [clipped]
  have bit : (Number.ofInt 1).intForBits.toNat = 1 := by decide +kernel
  change Runs _ _ (.done (Action.descend o (Number.ofInt 1).intForBits.toNat next)) _ _ ↔ _
  rw [bit]
  exact ArrayInstances.done_iff

theorem Self.infinite (self : Self h o) :
    ¬ Runs dispatch h (flattenIntoArray r target o 1 n .infinite) final out := by
  rw [flatten_iff]
  intro walk
  generalize eq : ({source := o,len := 1,depth := .infinite} : Frame) = f at walk
  induction walk with
  | done stop => cases eq; contradiction
  | abrupt _ bad | hole _ bad _ | write _ bad _ =>
    cases eq
    obtain ⟨_,absurd⟩ := (self.inspect (initial := initial) (opts := opts) (policy := policy)
      (host := host) r .infinite (next := .infinite) rfl _ _).mp bad
    cases absurd
  | descend _ into _ _ ih _ | propagate _ into _ ih =>
    cases eq
    obtain ⟨rfl,ident⟩ := (self.inspect (initial := initial) (opts := opts) (policy := policy)
      (host := host) r .infinite (next := .infinite) rfl _ _).mp into
    cases ident
    exact ih self rfl

theorem finished (stop : f.len ≤ f.index) (walk : Walk δ r target h f n final out) :
    final = h ∧ out = .ok n := by
  cases walk <;> first | exact ⟨rfl,rfl⟩ | omega

/-- A finite depth on the same self-reference consumes exactly that
many recursive calls. All observable effects then come from depth zero. -/
theorem Self.finite (self : Self h o) (d : Nat) :
    Runs dispatch h (flattenIntoArray r target o 1 n (.finite d)) final out ↔
    Runs dispatch h (flattenIntoArray r target o 1 n (.finite 0)) final out := by
  simp only [flatten_iff]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih]
    have act := self.inspect (initial := initial) (opts := opts) (policy := policy)
      (host := host) (target := target) (n := n) r (.finite (d+1)) (next := .finite d) rfl
    constructor
    · intro go
      cases go with
      | done stop => contradiction
      | abrupt _ bad | hole _ bad _ | write _ bad _ =>
        obtain ⟨_,no⟩ := (act _ _).mp bad
        cases no
      | descend _ into child rest =>
        obtain ⟨rfl,ident⟩ := (act _ _).mp into
        cases ident
        obtain ⟨rfl,rfl⟩ := finished (by exact Nat.le_refl 1) rest
        exact child
      | propagate _ into child =>
        obtain ⟨rfl,ident⟩ := (act _ _).mp into
        cases ident
        exact child
    · intro inner
      cases out with
      | ok => exact .descend (by exact Nat.zero_lt_one) act.run inner (.done (Nat.le_refl 1))
      | error => exact .propagate (by exact Nat.zero_lt_one) act.run inner

open DestructuringAudit.Fresh (ready_new install)

def makeCycle (r : Realm) : Program ObjectId := do
  let o ← arrayCreate r 0
  createDataPropertyOrThrow o (key "0") (.object o)
  return o

theorem make (free : h.objects o = none) (r : Realm) :
    ∃ z, Runs dispatch h (makeCycle r) z (.ok o) ∧ Self z o := by
  let c := ArrayInstances.initial r 0
  let b := install c 0 0 (key "0") (.object o)
  let mid := h.set o c
  have new : Runs dispatch h (arrayCreate r 0) mid (.ok o) := .step (.alloc free) .done
  have fmt : Number.ToString (Number.ofInt 0) decimal (lit "0") := by rfl
  have put : Runs dispatch mid (createDataPropertyOrThrow o (key "0") (.object o))
      (mid.set o b) (.ok ()) := ((ready_new r).definition
        (TemplateAudit.ecma initial opts host policy) (Heap.get_set h o c) fmt (.object o)).run
  refine ⟨_,Runs.bind_normal (k := fun x => Program.bind
    (createDataPropertyOrThrow x (key "0") (.object x)) (fun _ => .done x)) new
      (Runs.bind_normal put .done),⟨b,Heap.get_set ..,rfl,rfl,?_,?_⟩⟩
  · exact ((ready_new r).install fmt (.object o)).written
  · have length := ((ready_new r).install fmt (.object o)).ready.shape
    exact length.length

end Ecma262.Runtime.Flatten
