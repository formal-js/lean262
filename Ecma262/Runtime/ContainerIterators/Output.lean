module

public import Ecma262.Runtime.StandardConstructors.Generic.Special
public import Ecma262.Runtime.EnumerationAudit.Results
public import Ecma262.Runtime.SimpleAudit.Suspension
public import Ecma262.CollectionOrder.Cursor

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open Collections Enumeration StandardConstructors
open DestructuringAudit.Fresh (install)
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2200

structure Installed (h : Heap) (id : ObjectId) (r : Realm) (code : Builtin) : Prop where
  live : ∃ c, h.objects id = some c ∧ c.realm = some r ∧ c.flavor = .builtin code ∧ c.callable = true

/-- All results use ordinary data properties in the result realm. -/
theorem result (caller : Realm) (opts : ScriptSyntax.Options) (host : Host) (policy : Option Sort.Policy)
    {h : Heap} {id : ObjectId} (fresh : h.objects id = none) (r : Realm) (v : Value) (done : Bool) :
    Runs (ecmaDispatch caller opts host policy) h (createIterResultObject r v done)
      (publish r h id v done) (.ok id) :=
  (create_iff (fun _ _ _ _ _ => rfl)).mpr ⟨id,fresh,rfl,rfl⟩

def firstCell (r : Realm) (v : Value) :=
  install (ArrayInstances.initial r 0) 0 0 (key "0") v

def pairCell (r : Realm) (a b : Value) :=
  install (firstCell r a) 1 1 (key "1") b

def pairHeap (r : Realm) (h : Heap) (id : ObjectId) (a b : Value) :=
  ((h.set id (ArrayInstances.initial r 0)).set id (firstCell r a)).set id (pairCell r a b)

variable {h : Heap} {id : ObjectId} {δ : Dispatch}

/-- For the two decimal keys all permitted number renderings give the
same index. Each definition grows this fresh Array's length by one. -/
private theorem add {proto : ObjectId} {vs : List Value} {c : Cell} {k : Key}
    (arrays : TemplateAudit.Arrays δ) (live : h.objects id = some c)
    (state : Array.Contents proto vs.length vs c) (index : Ordinary.arrayIndex k = some vs.length)
    (v : Value) :
    let updated := install c vs.length vs.length k v
    TemplateAudit.Exact δ h (indexKey vs.length) h k ∧
      TemplateAudit.Exact δ h (createDataPropertyOrThrow id k v) (h.set id updated) () ∧
      Array.Contents proto (vs.length+1) (vs ++ [v]) updated := by
  intro updated
  have lt := ArrayInstances.index_bound index
  obtain ⟨s,idx,render⟩ := TemplateAudit.key_at δ h (i := vs.length) (by omega)
  cases ArrayInstances.index_unique idx index
  obtain ⟨_,text,valid,eq⟩ := (DestructuringAudit.Fresh.index_run _ _ _ _).mp render.run
  cases eq
  refine ⟨render,state.ready.definition arrays live valid v,?_⟩
  have grow := state.add v idx valid
  simpa [DestructuringAudit.Fresh.newLength,show vs.length < 2^32-1 by omega,updated] using grow

theorem pair (arrays : TemplateAudit.Arrays δ) (fresh : h.objects id = none) (r : Realm) (a b : Value) :
    Runs δ h (createArrayFromList r [a,b]) (pairHeap r h id a b) (.ok id) ∧
      Array.Contents r.arrayProto 2 [a,b] (pairCell r a b) := by
  let c := ArrayInstances.initial r 0
  have initial : Array.Contents r.arrayProto 0 [] c := Array.fresh r r.arrayProto (by decide)
  obtain ⟨i,putA,s⟩ := add (vs := []) arrays (h.get_set id c) initial
    (k := key "0") (by decide +kernel) a
  obtain ⟨j,putB,final⟩ := add (vs := [a]) arrays ((h.set id c).get_set id (firstCell r a)) s
    (k := key "1") (by change _ = some 1;decide +kernel) b
  refine ⟨.step (.alloc fresh) ?_,final⟩
  change Runs δ _ (Array.fill id 0 [a,b]) _ _
  rw [Array.fill_cons,Array.fill_cons]
  exact i.run.bind_normal (putA.run.bind_normal (j.run.bind_normal (putB.run.bind_normal .done)))

def materialize (r : Realm) : Yield → Program Value
  | .item v => .done v
  | .array a b => do return .object (← createArrayFromList r [a,b])

def deliver (r : Realm) (h : Heap) (id : ObjectId) : Yield → Heap
  | .item _ => h
  | .array a b => pairHeap r h id a b

def value (id : ObjectId) : Yield → Value
  | .item v => v
  | .array .. => .object id

def space (h : Heap) (id : ObjectId) : Yield → Prop
  | .item _ => True
  | .array .. => h.objects id = none

theorem delivered (arrays : TemplateAudit.Arrays δ) (r : Realm) (y : Yield) (free : space h id y) :
    Runs δ h (materialize r y) (deliver r h id y) (.ok (value id y)) := by
  cases y with
  | item => exact .done
  | array a b => exact Runs.bind_normal (pair arrays free r a b).1 .done

theorem kept (r : Realm) (y : Yield) (free : space h id y) {o : ObjectId} {c : Cell}
    (live : h.objects o = some c) : (deliver r h id y).objects o = some c := by
  cases y with
  | item => exact live
  | array a b =>
    have sep : o ≠ id := by rintro rfl; change h.objects o = none at free; rw [live] at free; contradiction
    simp [deliver,pairHeap,Heap.set,sep,live]

end Ecma262.Runtime.ContainerIterators
