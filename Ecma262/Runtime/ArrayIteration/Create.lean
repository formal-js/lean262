module

public import Ecma262.Runtime.ArrayIteration.Installation
public import Ecma262.Runtime.ContainerIterators.ArrayGrowth

@[expose] public section

namespace Ecma262.Runtime.ArrayIteration
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (Entry enter wrap)
open StandardConstructors.Generic (iterCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o g fn id pairId err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value : Value} {kind : IterKind}
  {c source latest : Cell} {i len n : Nat} {it live : ArrayIterator}
local notation "dispatch" => ecmaDispatch initial opts host policy

open StandardObjects (own Attributes)
open TemplateAudit (Exact)
open ProxyAudit (exact_bind exact_data)

def name : IterKind → JSString
  | .key => lit "keys"
  | .value => lit "values"
  | .pair => lit "entries"

def create (r : Realm) (recv : Value) (kind : IterKind) :=
  followed (objectFor r recv) fun o =>
    followed (allocate (iterCell r o kind)) fun g => success (Value.object g)

theorem produces (ins : Flatten.Installed r h) (kind : IterKind) :
    ∃ f, Flatten.Link r h (name kind) 0 (.arrayIter kind) f := by
  apply ins.methods
  simp only [StandardConstructors.Generic.catalog,List.mem_append]
  right
  cases kind <;> simp [name]

theorem values (ins : Flatten.Installed r h) :
    Flatten.Link r h (name .value) 0 (.arrayIter .value) r.arrayValues := by
  obtain ⟨f,desc,entry⟩ := produces ins .value
  have eq : f = r.arrayValues := by
    simpa [Attributes.data] using desc.symm.trans ins.alias.2
  subst f
  exact ⟨desc,entry⟩

theorem creation (ins : Flatten.Installed r h)
    (link : Flatten.Link r h (name kind) 0 (.arrayIter kind) fn) :
    Runs dispatch h (Flatten.publicCall r (name kind) recv args) final out ↔
      ArrayPublic.observe r fn (create r recv kind) h final out :=
  ArrayPublic.observed ins link (ContainerIterators.Array.coercion ..)

def symbolCall (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let f ← get r.arrayProto (.sym r.iteratorSymbol)
  call f recv args

/-- The two property reads obtain the very same built-in function object.
In particular extracting the symbol property doesn't create a new function
whose display name or realm could differ. -/
theorem same_method (ins : Flatten.Installed r h) :
    Exact dispatch h (get r.arrayProto (.sym r.iteratorSymbol)) h (.object r.arrayValues) ∧
    Exact dispatch h (get r.arrayProto (key "values")) h (.object r.arrayValues) := by
  obtain ⟨c,found,flavor,plain,_⟩ := ins.array
  obtain ⟨a,b⟩ := ins.alias
  simp only [own,found,Option.bind_some,Attributes.data] at a b
  constructor
  · apply exact_data found _ a
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,arrayBody,ordinaryBody]
  · apply exact_data found _ b
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,arrayBody,ordinaryBody]

theorem alias_iff (ins : Flatten.Installed r h) :
    Runs dispatch h (symbolCall r recv args) final out ↔
    Runs dispatch h (Flatten.publicCall r (name .value) recv args) final out := by
  obtain ⟨a,b⟩ := same_method (initial := initial) (opts := opts) (host := host) (policy := policy) ins
  change Runs _ _ (Program.bind _ _) _ _ ↔
    Runs _ _ (Program.bind (get r.arrayProto (key "values")) (fun f => call f recv args)) _ _
  rw [exact_bind a,exact_bind b]

/-- An object receiver requires no access at creation time, even to its
length or its TypedArray buffer. Only the iterator itself is allocated. -/
theorem object_iff (ins : Flatten.Installed r h) :
    Runs dispatch h (Flatten.publicCall r (name kind) (.object o) args) final out ↔
    ∃ g, h.objects g = none ∧ final = h.set g (iterCell r o kind) ∧ out = .ok (.object g) := by
  obtain ⟨f,link⟩ := produces ins kind
  rw [creation ins link]
  cases out with
  | ok result =>
    simp only [ArrayPublic.observe,create,objectFor,followed_success]
    simp only [followed_ok,allocate,success]
    constructor
    · rintro ⟨_,⟨_,_,⟨_,fresh,rfl,eq⟩,rfl,ans⟩,rfl⟩
      cases eq
      exact ⟨_,fresh,rfl,ans⟩
    · rintro ⟨g,fresh,rfl,eq⟩
      exact ⟨_,⟨_,_,⟨g,fresh,rfl,rfl⟩,rfl,eq⟩,rfl⟩
  | error e =>
    simp [ArrayPublic.observe,create,objectFor,followed_error,allocate,success]

theorem iter_slots (r : Realm) (o : ObjectId) (kind : IterKind) :
    let it := iterCell r o kind
    it.flavor = .ordinary ∧ it.base.extensible = true ∧
      it.base.prototype = some r.arrayIteratorProto ∧ it.base.order = [] ∧
      it.arrayIterator = some ⟨some o,0,kind⟩ ∧ it.callable = false ∧ it.constructor = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.ArrayIteration
