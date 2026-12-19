module

public import Ecma262.Runtime.NumberAudit.Results
public import Ecma262.Runtime.ProxyAudit.Access
public import Ecma262.Runtime.CollectionAbruptBase

@[expose] public section

namespace Ecma262.Runtime.NumberAudit
open NumberFormat ReferenceRecords
open WeakConstructors (Entry enter wrap)
open OperatorsAudit (coercion run_coercion followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h mid final : Heap} {δ : Dispatch} {args : List Value}
  {fn err : ObjectId} {op : Method} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {x y : Number} {m : Magnitude}
local notation "dispatch" => ecmaDispatch initial opts host policy

open StandardObjects (own Attributes)

/-- Get the original function from Number.prototype and apply it with the
supplied receiver, including borrowed calls and primitive arguments. -/
def publicCall (r : Realm) (op : Method) (recv : Value) (args : List Value) : Program Value := do
  let f ← get r.numberProto (.str (label op))
  call f recv args

theorem Installed.prototype (installed : Installed r h) : unboxed h (.object r.numberProto) .zero := by
  obtain ⟨c,found,_,_,_,_,_,_,box⟩ := installed.ordinary
  exact .inr ⟨_,_,rfl,found,box⟩

theorem Installed.public_iff (installed : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op recv args) final out ↔
    Runs dispatch h (wrap r fn (builtinCall r fn (code op) recv args opts)) final out := by
  obtain ⟨c,found,flavor,plain,_⟩ := installed.ordinary
  obtain ⟨desc,entry⟩ := link
  simp only [own,found,Option.bind_some,Attributes.data] at desc
  have read : TemplateAudit.Exact dispatch h (get r.numberProto (.str (label op))) h (.object fn) := by
    apply ProxyAudit.exact_data found _ desc
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain,ordinaryBody]
  change Runs _ _ (Program.bind (get r.numberProto (.str (label op)))
    (fun v => call v recv args)) _ _ ↔ _
  rw [ProxyAudit.exact_bind read,entry.call_iff]

theorem builtin :
    Runs δ h (builtinCall r fn (code op) recv args opts) final out ↔
      behavior δ r op recv (argument args 0) h final out := by
  change run δ _ _ _ _ ↔ _
  rw [algorithm]

theorem Installed.success (installed : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op recv args) final (.ok v) ↔
    ∃ stop x y, unboxed h recv x ∧
      argumentStep dispatch r (argument args 0) op (enter h r fn) stop (.ok y) ∧
      allowed op x (argument args 0) y ∧
      calculate r op x (argument args 0) y stop stop (.ok v) ∧
      final = {stop with contexts := h.contexts} := by
  rw [installed.public_iff link,wrap,GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,builtin,normal,enter]
  constructor
  · rintro ⟨_,⟨_,_,a,b,c,d⟩,e⟩
    exact ⟨_,_,_,a,b,c,d,e⟩
  · rintro ⟨_,_,_,a,b,c,d,e⟩
    exact ⟨_,⟨_,_,a,b,c,d⟩,e⟩

/-- An incompatible receiver fails before any coercion. With a number or a
Number wrapper, a conversion throw or post-conversion RangeError instead
uses the actual heap left by conversion. -/
theorem Installed.error (installed : Installed r h) (link : Link r h op fn) :
    Runs dispatch h (publicCall r op recv args) final (.error reason) ↔
    ∃ mid stop raw,
      ((mid = enter h r fn ∧ wrong h recv ∧ raw = .fault .typeError) ∨
       ∃ x, unboxed h recv x ∧
         (argumentStep dispatch r (argument args 0) op (enter h r fn) mid (.error raw) ∨
          ∃ y, argumentStep dispatch r (argument args 0) op (enter h r fn) mid (.ok y) ∧
            ¬allowed op x (argument args 0) y ∧ raw = .fault .rangeError)) ∧
      CollectionAbrupt.Published r mid raw stop reason ∧ final = {stop with contexts := h.contexts} := by
  rw [installed.public_iff link,wrap,GlobalAudit.restored]
  simp only [CollectionAbrupt.expose_error,builtin,abrupt,enter]
  constructor
  · rintro ⟨_,⟨_,_,a,b⟩,c⟩
    exact ⟨_,_,_,a,b,c⟩
  · rintro ⟨_,_,_,a,b,c⟩
    exact ⟨_,⟨_,_,a,b⟩,c⟩

theorem Installed.bound (installed : Installed r h)
    (go : Runs dispatch h (publicCall r op recv args) final (.ok v)) : size v ≤ limit op := by
  obtain ⟨_,link⟩ := installed.methods op
  obtain ⟨_,_,_,_,_,_,done_,_⟩ := (installed.success link).mp go
  exact (result.normal done_).2.2

theorem Installed.accepted (installed : Installed r h) (link : Link r h op fn)
    (brand : unboxed h recv x)
    (step : argumentStep dispatch r (argument args 0) op (enter h r fn) mid (.ok y))
    (valid : allowed op x (argument args 0) y) :
    ∃ v, Runs dispatch h (publicCall r op recv args) {mid with contexts := h.contexts} (.ok v) := by
  obtain ⟨v,go⟩ := (result (r := r)).total valid mid
  exact ⟨_,(installed.success link).mpr ⟨_,_,_,brand,step,valid,go,rfl⟩⟩

theorem Installed.incompatible (installed : Installed r h) (bad : wrong h recv)
    (space : h.objects err = none) :
    Runs dispatch h (publicCall r op recv args) (h.set err (errorCell (r.errorProto (.native .typeError))))
      (.error (.thrown (.object err))) := by
  obtain ⟨_,link⟩ := installed.methods op
  exact (installed.error link).mpr
    ⟨_,_,_,.inl ⟨rfl,bad,rfl⟩,⟨_,space,rfl,rfl⟩,rfl⟩

theorem Installed.range (installed : Installed r h) (link : Link r h op fn)
    (brand : unboxed h recv x)
    (step : argumentStep dispatch r (argument args 0) op (enter h r fn) mid (.ok y))
    (bad : ¬allowed op x (argument args 0) y) (space : mid.objects err = none) :
    Runs dispatch h (publicCall r op recv args)
      {mid.set err (errorCell (r.errorProto (.native .rangeError))) with contexts := h.contexts}
      (.error (.thrown (.object err))) := by
  exact (installed.error link).mpr
    ⟨_,_,_,.inr ⟨_,brand,.inr ⟨_,step,bad,rfl⟩⟩,⟨_,space,rfl,rfl⟩,rfl⟩

theorem Installed.thrown (installed : Installed r h) (link : Link r h op fn)
    (brand : unboxed h recv x)
    (step : argumentStep dispatch r (argument args 0) op (enter h r fn) mid (.error (.thrown v))) :
    Runs dispatch h (publicCall r op recv args) {mid with contexts := h.contexts} (.error (.thrown v)) := by
  exact (installed.error link).mpr ⟨_,_,_,.inr ⟨_,brand,.inl step⟩,⟨rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.NumberAudit
