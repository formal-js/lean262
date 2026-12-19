module

public import Ecma262.Runtime.BigIntAudit.Prototype
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.Runtime.GlobalAudit.Evaluation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int} {base : Radix}


open ReferenceRecords
open CollectionAbrupt (expose_error Published)

noncomputable def effect (δ : Dispatch) (r : Realm) (op : Method) (recv : Value)
    (args : List Value) : Effect Value :=
  match op with
  | .asIntN => Width.effect δ r true (argument args 0) (argument args 1)
  | .asUintN => Width.effect δ r false (argument args 0) (argument args 1)
  | .toString => Prototype.formatted δ r recv (argument args 0)
  | .toLocaleString => Prototype.locale r recv
  | .valueOf => Prototype.valueOf recv

theorem steps : run δ (builtinCall r fn op.code recv args opts) = effect δ r op recv args := by
  cases op with
  | asIntN =>
    rw [show Method.asIntN = Width.method true from rfl,Width.program]
    exact Width.narrow_steps
  | asUintN =>
    rw [show Method.asUintN = Width.method false from rfl,Width.program]
    exact Width.narrow_steps
  | toString => exact Prototype.formatted_steps
  | valueOf => exact Prototype.value_method
  | toLocaleString => exact Prototype.locale_method

private theorem readData {k : Key} {c : Cell} (live : h.objects o = some c)
    (plain : (c.flavor = .ordinary ∧ c.typedArray = none) ∨ c.flavor = .builtin .bigintCtor)
    (desc : own h o k = some ⟨.data value writable,en,config⟩) :
    Runs (ecmaDispatch caller opts host policy) h (get o k) h (.ok value) := by
  simp only [own,live,Option.bind_some] at desc
  refine .step (.invoke live (body := ordinaryGet o k (.object o)) ?_ ?_) .done
  · rcases plain with ⟨f,t⟩|f
    · simp [ecmaDispatch,runtimeDispatch,objectDispatch,f,t,ordinaryBody]
    · simp [ecmaDispatch,runtimeDispatch,f,builtinBody,ordinaryBody]
  refine .step (.invoke live (body := .done (some ⟨.data value writable,en,config⟩)) ?_ .done) .done
  rcases plain with ⟨f,t⟩|f
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,f,t,ordinaryBody,desc]
  · simp [ecmaDispatch,runtimeDispatch,f,builtinBody,ordinaryBody,desc]

theorem Installed.lookup (installed : Installed r h) (op : Method) :
    ∃ fn, Runs (ecmaDispatch caller opts host policy) h (get (op.target r) (.str op.name))
      h (.ok (.object fn)) ∧ Link r h op fn := by
  obtain ⟨fn,link⟩ := installed.methods op
  obtain ⟨_,live,f,t,_⟩ := installed.prototype
  obtain ⟨_,ctor,g,_⟩ := installed.ctor.function
  refine ⟨_,?_,link⟩
  cases op <;> first | exact readData live (.inl ⟨f,t⟩) link.1 | exact readData ctor (.inr g) link.1

theorem Installed.tag_read (installed : Installed r h) :
    Runs (ecmaDispatch caller opts host policy) h (get r.bigintProto (.sym r.tagSymbol))
      h (.ok (.string (lit "BigInt"))) := by
  obtain ⟨_,live,f,t,_⟩ := installed.prototype
  exact readData live (.inl ⟨f,t⟩) installed.tag

/-- Includes effects of conversion hooks in their evaluated order and reifies
pending faults in the built-in's realm. Previously thrown values retain identity. -/
def observed (δ : Dispatch) (r : Realm) (h : Heap) (fn : ObjectId) (op : Method)
    (recv : Value) (args : List Value) (final : Heap) : Outcome Value → Prop
  | .ok v => ∃ last, effect δ r op recv args (enter h r fn) last (.ok v) ∧
      final = {last with contexts := h.contexts}
  | .error e => ∃ mid last reason, effect δ r op recv args (enter h r fn) mid (.error reason) ∧
      Published r mid reason last e ∧ final = {last with contexts := h.contexts}

theorem Link.observed_iff (link : Link r h op fn) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) final out ↔
      observed (ecmaDispatch caller opts host policy) r h fn op recv args final out := by
  rw [link.2.call_iff,wrap,GlobalAudit.restored]
  cases out with
  | ok v =>
    simp only [BufferConstructors.exposed_ok,observed,enter,← steps (fn := fn) (opts := opts),run]
  | error e =>
    simp only [expose_error,observed,enter,← steps (fn := fn) (opts := opts),run]
    constructor
    · rintro ⟨_,⟨_,_,go,pub⟩,back⟩
      exact ⟨_,_,_,go,pub,back⟩
    · rintro ⟨_,_,_,go,pub,back⟩
      exact ⟨_,⟨_,_,go,pub⟩,back⟩

theorem Installed.dispatch (installed : Installed r h) (op : Method) :
    let d := ecmaDispatch caller opts host policy
    ∃ fn, Runs d h (get (op.target r) (.str op.name)) h (.ok (.object fn)) ∧
      ∀ recv args final out, Runs d h (call (.object fn) recv args) final out ↔
        observed d r h fn op recv args final out := by
  obtain ⟨fn,found,link⟩ := installed.lookup (caller := caller) (opts := opts)
    (host := host) (policy := policy) op
  exact ⟨fn,found,fun _ _ _ _ => link.observed_iff⟩

end Ecma262.Runtime.BigIntAudit
