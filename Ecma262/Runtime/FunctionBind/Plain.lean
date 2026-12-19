module

public import Ecma262.Runtime.FunctionBind.Trace

@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open ReferenceRecords
open FunctionPrototype (Installed Link publicCall)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {obj target : ObjectId}
    {boundThis recv len label : Value} {before args : List Value} {c : Cell}
    {p : Option ObjectId} {ctor : Bool} {count : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- Functions that use ordinary property and prototype operations. -/
def Conventional (c : Cell) : Prop :=
  (∃ code, c.flavor = .builtin code) ∨ (∃ code, c.flavor = .function code) ∨
  (∃ f v args, c.flavor = .bound f v args ∧ c.typedArray = none)

structure Plain (c : Cell) (len label : Value) : Prop where
  routes : Conventional c
  callable : c.callable = true
  length : ∃ w e k, c.base.own lengthKey = some ⟨.data len w,e,k⟩
  name : ∃ w e k, c.base.own (key "name") = some ⟨.data label w,e,k⟩

theorem Conventional.proto (kind : Conventional c) (live : h.objects target = some c) :
    method dispatch target .getProto h final out ↔
      final = h ∧ out = .ok c.base.prototype := by
  rw [← run_invoke,run,StringInstances.invoke_iff live (p := .done c.base.prototype)]
  · exact ArrayInstances.done_iff
  · rcases kind with ⟨_,fl⟩|⟨_,fl⟩|⟨_,_,_,fl,no⟩ <;>
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,functionBody,builtinBody,
        boundBody,ordinaryBody, *]

theorem Conventional.own (kind : Conventional c) (live : h.objects target = some c) (k : Key) :
    method dispatch target (.own k) h final out ↔
      final = h ∧ out = .ok (c.base.own k) := by
  rw [← run_invoke,run,StringInstances.invoke_iff live (p := .done (c.base.own k))]
  · exact ArrayInstances.done_iff
  · rcases kind with ⟨_,fl⟩|⟨_,fl⟩|⟨_,_,_,fl,no⟩ <;>
      simp [ecmaDispatch,runtimeDispatch,objectDispatch,functionBody,builtinBody,
        boundBody,ordinaryBody, *]

theorem Conventional.data (kind : Conventional c) (live : h.objects target = some c)
    {k : Key} {v : Value} (prop : ∃ w e q, c.base.own k = some ⟨.data v w,e,q⟩) :
    method dispatch target (.get k (.object target)) h final out ↔
      final = h ∧ out = .ok v := by
  rw [← run_invoke,run]
  obtain ⟨_,_,_,desc⟩ := prop
  apply ProxyAudit.exact_data live _ desc
  rcases kind with ⟨_,fl⟩|⟨_,fl⟩|⟨_,_,_,fl,no⟩ <;>
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,functionBody,builtinBody,
      boundBody,ordinaryBody, *]

theorem Plain.creation (kind : Conventional c) (live : h.objects target = some c) :
    Created dispatch target boundThis before h mid obj p ctor ↔
      p = c.base.prototype ∧ ctor = c.constructor ∧ h.objects obj = none ∧
      mid = h.set obj (fresh p ctor target boundThis before) := by
  unfold Created
  simp only [kind.proto live,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,found,rfl,free,rfl⟩
    rw [live] at found; cases found; exact ⟨rfl,rfl,free,rfl⟩
  · rintro ⟨rfl,rfl,free,rfl⟩; exact ⟨_,_,⟨rfl,rfl⟩,live,rfl,free,rfl⟩

theorem Plain.measure (plain : Plain c len label) (live : h.objects target = some c) :
    FunctionBind.length dispatch target count h final out ↔
      final = h ∧ out = .ok (adjust count len) := by
  obtain ⟨_,_,_,desc⟩ := plain.length
  rw [length_iff]
  constructor
  · rintro (⟨_,own,_⟩|⟨own,_⟩|⟨_,_,own,rest⟩)
    · cases ((plain.routes.own live _).mp own).2
    · obtain ⟨_,bad⟩ := (plain.routes.own live _).mp own
      rw [desc] at bad; cases bad
    · obtain ⟨rfl,_⟩ := (plain.routes.own live _).mp own
      rcases rest with ⟨_,bad,_⟩|⟨_,read,rfl⟩
      · cases ((plain.routes.data live plain.length).mp bad).2
      · obtain ⟨rfl,eq⟩ := (plain.routes.data live plain.length).mp read
        cases eq; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .inr (.inr ⟨_,_,(plain.routes.own live _).mpr ⟨rfl,by rw [desc]⟩,
      .inr ⟨_,(plain.routes.data live plain.length).mpr ⟨rfl,rfl⟩,rfl⟩⟩)

theorem Plain.target_after (plain : Plain c len label) (live : h.objects target = some c)
    (start : Created dispatch target boundThis before h mid obj p ctor) (updated : Cell) :
    mid.objects target = some c ∧ (mid.set obj updated).objects target = some c := by
  obtain ⟨_,_,free,rfl⟩ := (Plain.creation plain.routes live).mp start
  have ne : target ≠ obj := by rintro rfl; rw [live] at free; contradiction
  rw [Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ ne,Heap.get_other _ _ _ _ ne]
  exact ⟨live,live⟩

theorem Plain.private_cell (plain : Plain c len label) (live : h.objects target = some c) :
    Private dispatch target boundThis before h := by
  constructor
  · intro mid obj p ctor after n start measured
    have old := (plain.target_after live start c).1
    obtain ⟨rfl,_⟩ := (plain.measure old).mp measured
    exact start.live
  · intro mid obj p ctor after n z v start measured read
    have old := plain.target_after live start (sized (fresh p ctor target boundThis before) n)
    obtain ⟨rfl,_⟩ := (plain.measure old.1).mp measured
    obtain ⟨rfl,_⟩ := (plain.routes.data old.2 plain.name).mp read
    exact Heap.get_set ..

def completeHeap (h : Heap) (obj : ObjectId) (start : Cell) (n : Number) (s : JSString) :=
  ((h.set obj start).set obj (sized start n)).set obj (named (sized start n) s)

theorem Plain.exact (plain : Plain c len label) (live : h.objects target = some c) :
    Runs dispatch h (functionBind (.object target) boundThis before) final out ↔
      ∃ obj s, h.objects obj = none ∧ s.val = prefixed (rawName label) ∧
        final = completeHeap h obj (fresh c.base.prototype c.constructor target boundThis before)
          (adjust before.length len) s ∧ out = .ok (.object obj) := by
  rw [trace_iff live plain.callable (plain.private_cell live)]
  constructor
  · intro tr
    cases tr with
    | proto fail => cases ((plain.routes.proto live).mp fail).2
    | measure start fail =>
      cases ((plain.measure (plain.target_after live start c).1).mp fail).2
    | lookup start measured _ fail =>
      obtain ⟨rfl,_⟩ := (plain.measure (plain.target_after live start c).1).mp measured
      cases ((plain.routes.data (plain.target_after live start _).2 plain.name).mp fail).2
    | returned start measured _ read _ pref =>
      obtain ⟨rfl,eq⟩ := (plain.measure (plain.target_after live start c).1).mp measured
      cases eq
      obtain ⟨rfl,eq⟩ := (plain.routes.data (plain.target_after live start _).2 plain.name).mp read
      cases eq
      obtain ⟨rfl,rfl,free,rfl⟩ := (Plain.creation plain.routes live).mp start
      exact ⟨_,_,free,pref,rfl,rfl⟩
  · rintro ⟨obj,s,free,pref,rfl,rfl⟩
    let f := fresh c.base.prototype c.constructor target boundThis before
    have first : Created dispatch target boundThis before h (h.set obj f) obj
        c.base.prototype c.constructor :=
      (Plain.creation plain.routes live).mpr ⟨rfl,rfl,free,rfl⟩
    have old := plain.target_after live first (sized f (adjust before.length len))
    exact .returned first ((plain.measure old.1).mpr ⟨rfl,rfl⟩) first.live
      ((plain.routes.data old.2 plain.name).mpr ⟨rfl,rfl⟩) (Heap.get_set ..) pref

/-- Absolute string representability is a real precondition of the
unguarded prefix operation, even on a non-proxy callable whose own
length and name are ordinary data. -/
theorem Plain.unrepresentable (plain : Plain c len label) (live : h.objects target = some c)
    (large : 2^53 ≤ 6 + (rawName label).val.length) :
    ¬ Runs dispatch h (functionBind (.object target) boundThis before) final out := by
  rw [plain.exact live]
  rintro ⟨_,s,_,pref,_⟩
  have bound := s.property
  rw [pref,prefix_length] at bound
  exact Nat.not_le.mpr bound large

end Ecma262.Runtime.FunctionBind
