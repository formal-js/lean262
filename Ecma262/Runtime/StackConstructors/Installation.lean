module

public import Ecma262.Runtime.WeakConstructors.Installation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StackConstructors
open StandardObjects
open WeakConstructors (Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def intrinsic (mode : Bool) : Intrinsic :=
  if mode then .AsyncDisposableStack else .DisposableStack

def symbol (r : Realm) (mode : Bool) := if mode then r.asyncDisposeSymbol else r.disposeSymbol

theorem intrinsic_id (mode : Bool) (r : Realm) :
    (intrinsic mode).binding r = (disposableName mode,r.disposableConstructor mode) ∧
    (intrinsic mode).globalName = some (disposableName mode) := by
  cases mode <;> exact ⟨rfl,rfl⟩

def title (mode : Bool) (op : DisposableMethod) :=
  if op = .disposed then lit "get disposed" else op.name mode

def description (op : DisposableMethod) (o : ObjectId) : Property :=
  if op = .disposed then ⟨.accessor (some o) none,false,true⟩ else Attributes.data {} (.object o)

structure MethodAt (r : Realm) (h : Heap) (mode : Bool) (op : DisposableMethod) : Prop where
  linked : ∃ o, own h (r.disposableProto mode) (.str (op.name mode)) = some (description op o) ∧
    Entry r h o (.disposable mode op) (title mode op) op.arity false

structure Record (r : Realm) (h : Heap) (mode : Bool) : Prop where
  ctor : Entry r h (r.disposableConstructor mode) (.disposableCtor mode) (disposableName mode) 0 true
  global : own h r.globalObject (.str (disposableName mode)) =
    some (Attributes.data {} (.object (r.disposableConstructor mode)))
  forward : own h (r.disposableConstructor mode) (key "prototype") =
    some (constant.data (.object (r.disposableProto mode)))
  backward : own h (r.disposableProto mode) (key "constructor") =
    some (Attributes.data {} (.object (r.disposableConstructor mode)))
  tag : own h (r.disposableProto mode) (.sym r.tagSymbol) =
    some (readOnly.data (.string (disposableName mode)))
  ordinary : ∃ c, h.objects (r.disposableProto mode) = some c ∧ c.flavor = .ordinary ∧
    c.typedArray = none ∧ c.base.prototype = some r.objectProto ∧
    c.disposable = none ∧ c.asyncDisposable = none ∧ c.undefinedSlots = []
  methods : ∀ op, MethodAt r h mode op
  alias : own h (r.disposableProto mode) (.sym (symbol r mode)) =
    own h (r.disposableProto mode) (.str (DisposableMethod.dispose.name mode))

def Installed (r : Realm) (h : Heap) := ∀ mode, Record r h mode

private def marker : Flavor → Option (Bool × Option DisposableMethod)
  | .builtin (.disposableCtor mode) => some (mode,none)
  | .builtin (.disposable mode op) => some (mode,some op)
  | _ => none

private def implementation (mode : Bool) : Option DisposableMethod → Builtin
  | none => .disposableCtor mode
  | some op => .disposable mode op

private def entry (r : Realm) (h : Heap) (o : ObjectId) (mode : Bool) (op : Option DisposableMethod)
    (name : JSString) (arity : Nat) (ctor : Bool) :=
  (h.objects o).any fun c => decide (marker c.flavor = some (mode,op) ∧ c.callable = true ∧
    c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string name)) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt arity))))

private def methodAt (r : Realm) (h : Heap) (mode : Bool) (op : DisposableMethod) :=
  let p := own h (r.disposableProto mode) (.str (op.name mode))
  let check := fun o => decide (p = some (description op o)) &&
    entry r h o mode (some op) (title mode op) op.arity false
  match p with
  | some ⟨.data (.object o) _,_,_⟩ | some ⟨.accessor (some o) _,_,_⟩ => check o
  | _ => false

private def operations := [DisposableMethod.adopt,.«defer»,.dispose,.disposed,.move,.use]

def verify (r : Realm) (h : Heap) :=
  [false,true].all fun mode =>
    let proto := r.disposableProto mode
    let ctor := r.disposableConstructor mode
    entry r h ctor mode none (disposableName mode) 0 true &&
    decide (own h r.globalObject (.str (disposableName mode)) = some (Attributes.data {} (.object ctor)) ∧
      own h ctor (key "prototype") = some (constant.data (.object proto)) ∧
      own h proto (key "constructor") = some (Attributes.data {} (.object ctor)) ∧
      own h proto (.sym r.tagSymbol) = some (readOnly.data (.string (disposableName mode))) ∧
      own h proto (.sym (symbol r mode)) = own h proto (.str (DisposableMethod.dispose.name mode))) &&
    ((h.objects proto).any fun c =>
      match c.flavor with
      | .ordinary => c.typedArray.isNone && decide (c.base.prototype = some r.objectProto) &&
          c.disposable.isNone && c.asyncDisposable.isNone && c.undefinedSlots.isEmpty
      | _ => false) &&
    operations.all (methodAt r h mode)

variable {r : Realm} {h : Heap} {mode : Bool}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o mode op name arity ctor = true) :
    Entry r h o (implementation mode op) name arity ctor := by
  cases found : h.objects o with
  | none => simp [entry,found] at ok
  | some c =>
    simp only [entry,found,Option.any_some,decide_eq_true_eq] at ok
    obtain ⟨mark,callable,rest⟩ := ok
    refine ⟨c,found,owners _ _ found callable,?_,callable,rest⟩
    unfold marker at mark
    split at mark <;> cases mark <;> assumption

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  intro mode
  have row := List.all_eq_true.mp ok mode (by cases mode <;> simp)
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at row
  obtain ⟨⟨⟨ctor,global,forward,backward,tag,alias⟩,ordinary⟩,methods⟩ := row
  refine ⟨entry_sound owners ctor,global,forward,backward,tag,?_,?_,alias⟩
  · cases found : h.objects (r.disposableProto mode) with
    | none => simp [found] at ordinary
    | some c =>
      simp only [found,Option.any_some] at ordinary
      split at ordinary <;> try contradiction
      simp at ordinary
      exact ⟨c,rfl,by assumption,ordinary.1.1.1.1,ordinary.1.1.1.2,
        ordinary.1.1.2,ordinary.1.2,ordinary.2⟩
  · intro op
    have yes := List.all_eq_true.mp methods op (by cases op <;> simp [operations])
    unfold methodAt at yes
    dsimp only at yes
    split at yes <;> try contradiction
    all_goals
      rw [Bool.and_eq_true_iff,decide_eq_true_eq] at yes
      exact ⟨_,yes.1,entry_sound owners yes.2⟩

theorem Record.disposer (live : Record r h mode) :
    ∃ o, own h (r.disposableProto mode) (.sym (symbol r mode)) =
        some (Attributes.data {} (.object o)) ∧
      own h (r.disposableProto mode) (.str (DisposableMethod.dispose.name mode)) =
        some (Attributes.data {} (.object o)) ∧
      Entry r h o (.disposable mode .dispose) (DisposableMethod.dispose.name mode) 0 false := by
  obtain ⟨o,desc,action⟩ := live.methods .dispose
  exact ⟨o,live.alias.trans desc,desc,action⟩

end Ecma262.Runtime.StackConstructors
