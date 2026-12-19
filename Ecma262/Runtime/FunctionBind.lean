module

public import Ecma262.Runtime.FunctionBind.Plain

@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open ReferenceRecords
open FunctionPrototype (Installed publicCall)
open WeakConstructors (enter Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h final : Heap} {obj target : ObjectId}
    {boundThis len label : Value} {args : List Value} {c : Cell}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Plain.public (ins : Installed r h) (plain : Plain c len label)
    (live : h.objects target = some c) :
    Runs dispatch h (publicCall r .bind (.object target) args) final out ↔
      ∃ obj s, h.objects obj = none ∧ s.val = prefixed (rawName label) ∧
        final = completeHeap h obj
          (fresh c.base.prototype c.constructor target (argument args 0) args.tail)
          (adjust args.tail.length len) s ∧ out = .ok (.object obj) := by
  obtain ⟨fn,_,observed⟩ := installed (initial := initial) (opts := opts) (host := host)
    (policy := policy) ins (.object target) args
  rw [observed,← run_bind_function]
  cases out with
  | ok v =>
    constructor
    · rintro ⟨_,body,rfl⟩
      obtain ⟨_,_,free,pref,rfl,eq⟩ := (plain.exact (h := enter h r fn) live).mp body
      exact ⟨_,_,free,pref,rfl,eq⟩
    · rintro ⟨obj,s,free,pref,rfl,eq⟩; cases eq
      exact ⟨_,(plain.exact (h := enter h r fn) live).mpr ⟨_,_,free,pref,rfl,rfl⟩,rfl⟩
  | error e =>
    constructor
    · rintro ⟨_,_,_,body,_⟩
      obtain ⟨_,_,_,_,_,bad⟩ := (plain.exact (h := enter h r fn) live).mp body
      contradiction
    · rintro ⟨_,_,_,_,_,bad⟩; contradiction

/-- Built-ins installed in another realm retain the target's
[[Prototype]]. The method itself still runs in the binder's realm. -/
theorem builtin {owner : Realm} {code : Builtin} {name : JSString} {arity : Nat} {ctor : Bool}
    (ins : Installed r h) (entry : Entry owner h target code name arity ctor) :
    Runs dispatch h (publicCall r .bind (.object target) args) final out ↔
      ∃ obj s, h.objects obj = none ∧ s.val = prefixed name ∧
        final = completeHeap h obj
          (fresh (some owner.functionProto) ctor target (argument args 0) args.tail)
          (adjust args.tail.length (.number (.ofInt arity))) s ∧ out = .ok (.object obj) := by
  obtain ⟨cell,seen,_,kind,enabled,serial,proto,lbl,len⟩ := entry.live
  have plain : Plain cell (.number (.ofInt arity)) (.string name) :=
    ⟨.inl ⟨_,kind⟩,enabled,⟨_,_,_,len⟩,⟨_,_,_,lbl⟩⟩
  rw [plain.public ins seen,proto,serial]
  rfl

theorem completed (h : Heap) (obj : ObjectId) (proto : Option ObjectId) (ctor : Bool)
    (target : ObjectId) (boundThis : Value) (before : List Value) (n : Number) (s : JSString) :
    Bound (completeHeap h obj (fresh proto ctor target boundThis before) n s)
      obj target boundThis before ctor :=
  ⟨_,Heap.get_set ..,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.FunctionBind
