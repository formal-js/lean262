module

public import Ecma262.Runtime.TypedIndex.With
public import Ecma262.Runtime.ArrayIteration

@[expose] public section

namespace Ecma262.Runtime.TypedIndex
open Collections (IterKind)
open ReferenceRecords
open WeakConstructors (enter)
open TypedConstructors (Abstract)
open TypedPublic (Link publicCall)
open OperatorsAudit (coercion run_coercion followed_assoc)
open ArraySearch (Mode hit miss normalize ascending descending)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {o target fn id err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v value search arg : Value} {kind : IterKind}
  {c backing : Cell} {i len n : Nat} {k : Key} {z : Extended}
  {view : TypedArraySlots} {b : BufferSlots} {w : TypedWitness}
local notation "dispatch" => ecmaDispatch initial opts host policy

open StandardConstructors.Generic (iterCell)
open StandardObjects (own Attributes)
open TemplateAudit (Exact)
open ProxyAudit (exact_bind exact_data)

def create (r : Realm) (o : ObjectId) (kind : IterKind) :=
  followed (allocate (iterCell r o kind)) fun g => success (Value.object g)

theorem iter :
    run δ (TypedFn.iter r recv kind) =
      followed (validate δ recv) fun w => create r w.obj kind := by
  simp only [TypedFn.iter,createArrayIterator,Bind.bind,pure,run_bind,run_validate,run_alloc,run_done]
  rfl

local instance : DecidableEq IterKind := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro eq; contradiction)

inductive Operation where
  | includes | indexOf | lastIndexOf | getAt | replaceAt | iter (kind : IterKind)
  deriving DecidableEq

def code : Operation → TypedMethod
  | .includes => .includes
  | .indexOf => .indexOf
  | .lastIndexOf => .lastIndexOf
  | .getAt => .getAt
  | .replaceAt => .replaceAt
  | .iter .key => .keys
  | .iter .pair => .entries
  | .iter .value => .values

def label : Operation → JSString
  | .includes => lit "includes"
  | .indexOf => lit "indexOf"
  | .lastIndexOf => lit "lastIndexOf"
  | .getAt => lit "at"
  | .replaceAt => lit "with"
  | .iter k => ArrayIteration.name k

def arity : Operation → Nat
  | .replaceAt => 2
  | .iter _ => 0
  | _ => 1

variable {op : Operation}
theorem listed (m : Operation) : (label m,arity m,code m) ∈ typedMethods := by
  cases m with
  | iter k => cases k <;> decide +kernel
  | _ => decide +kernel

def body (δ : Dispatch) (r : Realm) (op : Operation) (w : TypedWitness) (args : List Value) :=
  let x := argument args 0
  let y := argument args 1
  match op with
  | .includes => forward δ r w.obj w.length .includes x y
  | .indexOf => forward δ r w.obj w.length .strict x y
  | .lastIndexOf => backward δ r w.obj w.length x args[1]?
  | .getAt => followed (ArraySearch.normalize δ r x w.length) (pick δ w)
  | .replaceAt => followed (ArraySearch.normalize δ r x w.length) (replace δ r w y)
  | .iter k => create r w.obj k

def effect (δ : Dispatch) (r : Realm) (op : Operation) (recv : Value) (args : List Value) :=
  followed (validate δ recv) fun w => body δ r op w args

theorem algorithm :
    run δ (typedMethod r (code op) recv args) = effect δ r op recv args := by
  cases op with
  | includes => exact includes
  | indexOf => exact indexOf
  | lastIndexOf => exact lastIndexOf _
  | getAt => exact getAt
  | replaceAt => exact replaceAt
  | iter k => cases k <;> exact iter

theorem public_iff (ins : Abstract r h)
    (link : Link r h (label op) (arity op) (.typedMethod (code op)) fn) :
    Runs dispatch h (publicCall r (label op) recv args) final out ↔
      ArrayPublic.observe r fn (effect dispatch r op recv args) h final out :=
  TypedPublic.observed ins link algorithm

theorem public_methods (ins : Abstract r h) (op : Operation) :
    ∃ fn, Link r h (label op) (arity op) (.typedMethod (code op)) fn ∧
      ∀ final out, Runs dispatch h (publicCall r (label op) recv args) final out ↔
        ArrayPublic.observe r fn (effect dispatch r op recv args) h final out :=
  TypedPublic.all_methods ins (listed op) algorithm

def symbolCall (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  let f ← get r.typedArrayProto (.sym r.iteratorSymbol)
  call f recv args

theorem same_method (ins : Abstract r h) :
    ∃ f, Link r h (lit "values") 0 (.typedMethod .values) f ∧
      Exact dispatch h (get r.typedArrayProto (.sym r.iteratorSymbol)) h (.object f) ∧
      Exact dispatch h (get r.typedArrayProto (Runtime.key "values")) h (.object f) := by
  obtain ⟨f,prop,entry⟩ := ins.methods _ (listed (.iter .value))
  have link : Link r h (lit "values") 0 (.typedMethod .values) f := ⟨prop,entry⟩
  refine ⟨f,link,?_,TypedPublic.lookup ins link⟩
  obtain ⟨c,found,flavor,plain,_⟩ := ins.ordinary
  have sym := ins.iterator.trans link.1
  simp only [own,found,Option.bind_some,Attributes.data] at sym
  apply exact_data found _ sym
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]

theorem alias_iff (ins : Abstract r h) :
    Runs dispatch h (symbolCall r recv args) final out ↔
    Runs dispatch h (publicCall r (lit "values") recv args) final out := by
  obtain ⟨_,_,a,b⟩ := same_method (initial := initial) (opts := opts) (host := host) (policy := policy) ins
  change Runs _ _ (Program.bind _ _) _ _ ↔
    Runs _ _ (Program.bind (get r.typedArrayProto (Runtime.key "values")) (fun f => call f recv args)) _ _
  rw [exact_bind a,exact_bind b]

theorem observed_ok (ins : Abstract r h)
    (link : Link r h (label op) (arity op) (.typedMethod (code op)) fn) :
    Runs dispatch h (publicCall r (label op) recv args) final (.ok v) ↔
      ∃ m w stop, validate dispatch recv (enter h r fn) m (.ok w) ∧
        body dispatch r op w args m stop (.ok v) ∧ final = {stop with contexts := h.contexts} := by
  rw [public_iff ins link,ArrayPublic.observe]
  simp only [effect,followed_ok]
  constructor
  · rintro ⟨_,⟨_,_,a,b⟩,d⟩; exact ⟨_,_,_,a,b,d⟩
  · rintro ⟨_,_,_,a,b,d⟩; exact ⟨_,⟨_,_,a,b⟩,d⟩

/-- Creation validates, but does not retain the sampled length. All three
kinds allocate the initial state to which ArrayIteration.first applies. -/
theorem created (ins : Abstract r h)
    (link : Link r h (label (.iter kind)) 0 (.typedMethod (code (.iter kind))) fn) :
    Runs dispatch h (publicCall r (label (.iter kind)) recv args) final (.ok v) ↔
      ∃ m w g, validate dispatch recv (enter h r fn) m (.ok w) ∧
        m.objects g = none ∧ v = .object g ∧
        final = {m.set g (iterCell r w.obj kind) with contexts := h.contexts} := by
  rw [observed_ok (op := .iter kind) ins link]
  simp only [body,create,followed_ok,allocate,success]
  constructor
  · rintro ⟨_,_,_,go,⟨_,_,⟨_,fresh,rfl,eq⟩,rfl,val⟩,rfl⟩
    cases eq
    exact ⟨_,_,_,go,fresh,Except.ok.inj val,rfl⟩
  · rintro ⟨_,_,g,go,fresh,rfl,rfl⟩
    exact ⟨_,_,_,go,⟨_,_,⟨g,fresh,rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem empty_search (kind : op ∈ [.includes,.indexOf,.lastIndexOf]) (zero : w.length = 0) :
    body δ r op w args =
    success (if op = .includes then .boolean false else ArrayFn.missingIndex) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl <;> simp only [body,forward,backward,zero,ite_true] <;> rfl

end Ecma262.Runtime.TypedIndex
