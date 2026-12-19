module

public import Ecma262.Runtime.BigIntAudit.Dispatch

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
open Prototype (Branded unbox)

/-- The method is obtained by [[Get]] on the constructor or prototype,
then called with the given receiver and argument list. -/
def Public (δ : Dispatch) (r : Realm) (h : Heap) (op : Method) (recv : Value)
    (args : List Value) (final : Heap) (out : Outcome Value) : Prop :=
  ∃ fn, Runs δ h (get (op.target r) (.str op.name)) h (.ok (.object fn)) ∧
    Runs δ h (call (.object fn) recv args) final out

theorem Installed.ok (installed : Installed r h)
    (action : ∀ fn, effect (ecmaDispatch caller opts host policy) r op recv args
      (enter h r fn) (enter final r fn) (.ok value))
    (same : final.contexts = h.contexts) :
    Public (ecmaDispatch caller opts host policy) r h op recv args final (.ok value) := by
  obtain ⟨fn,found,link⟩ := installed.lookup (caller := caller) (opts := opts)
    (host := host) (policy := policy) op
  refine ⟨fn,found,link.observed_iff.mpr ⟨enter final r fn,action fn,?_⟩⟩
  rw [← same]; rfl

theorem Installed.fault (installed : Installed r h) (fresh : mid.objects err = none)
    (action : ∀ fn, effect (ecmaDispatch caller opts host policy) r op recv args
      (enter h r fn) (enter mid r fn) (.error (.fault kind)))
    (same : mid.contexts = h.contexts) :
    Public (ecmaDispatch caller opts host policy) r h op recv args
      (mid.set err (errorCell (r.errorProto (.native kind)))) (.error (.thrown (.object err))) := by
  obtain ⟨fn,found,link⟩ := installed.lookup (caller := caller) (opts := opts)
    (host := host) (policy := policy) op
  refine ⟨fn,found,link.observed_iff.mpr ⟨_,_,_,action fn,⟨err,fresh,rfl,rfl⟩,?_⟩⟩
  rw [← same]; rfl

theorem Branded.entered (yes : Branded h recv z) : Branded (enter h r fn) recv z := by
  rcases yes with eq|⟨o,c,eq,live,brand⟩
  · exact .inl eq
  · exact .inr ⟨o,c,eq,live,brand⟩

theorem Installed.valueOf (installed : Installed r h) (yes : Branded h recv z) :
    Public (ecmaDispatch caller opts host policy) r h .valueOf recv args h (.ok (.bigint z)) := by
  refine installed.ok (fun fn => ?_) rfl
  exact .inl ⟨_,z,Prototype.receiver_ok.mpr ⟨rfl,Branded.entered yes⟩,rfl,rfl⟩

theorem Installed.render (installed : Installed r h) (yes : Branded h recv z)
    (radix : ∀ fn, Prototype.radixEffect (ecmaDispatch caller opts host policy) r (argument args 0)
      (enter h r fn) (enter final r fn) (.ok base)) (same : final.contexts = h.contexts)
    (valid : Signed z base s) :
    Public (ecmaDispatch caller opts host policy) r h .toString recv args final (.ok (.string s)) := by
  refine installed.ok (fun fn => ?_) same
  exact Prototype.normal.mpr ⟨_,_,_,Branded.entered yes,radix fn,valid,rfl⟩

theorem Installed.decimal (installed : Installed r h) (yes : Branded h recv z)
    (valid : Signed z decimal s) :
    Public (ecmaDispatch caller opts host policy) r h .toString recv [] h (.ok (.string s)) :=
  installed.render yes (fun _ => ⟨rfl,rfl⟩) rfl valid

theorem Installed.localized (installed : Installed r h) (yes : Branded h recv z)
    (valid : Prototype.localized r.localeFormatPolicy.bigint z h h (.ok s)) :
    Public (ecmaDispatch caller opts host policy) r h .toLocaleString recv args h
      (.ok (.string s)) := by
  refine installed.ok (fun fn => ?_) rfl
  refine .inl ⟨_,z,Prototype.receiver_ok.mpr ⟨rfl,Branded.entered yes⟩,.inl ⟨_,s,?_,rfl,rfl⟩⟩
  cases t : r.localeFormatPolicy.bigint <;>
    simp only [t,Prototype.localized,Prototype.text,success] at valid ⊢ <;> exact ⟨trivial,valid.2⟩

def OnPrototype (op : Method) : Prop := op = .toString ∨ op = .valueOf ∨ op = .toLocaleString

/-- Unbranded receivers stop before all radix hooks. A fresh error
is allocated in the method realm, independently of the caller realm. -/
theorem Installed.reject (installed : Installed r h) (proto : OnPrototype op)
    (invalid : ∀ fn, unbox recv (enter h r fn) (enter h r fn) (.error (.fault .typeError)))
    (space : h.objects err = none) :
    Public (ecmaDispatch caller opts host policy) r h op recv args
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  refine installed.fault space (fun fn => ?_) rfl
  rcases proto with rfl|rfl|rfl <;> exact .inr ⟨_,invalid fn,rfl⟩

theorem Installed.bare_prototype (installed : Installed r h) (proto : OnPrototype op)
    (space : h.objects err = none) :
    Public (ecmaDispatch caller opts host policy) r h op (.object r.bigintProto) args
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  obtain ⟨c,live,_,_,no,_⟩ := installed.prototype
  apply installed.reject proto _ space
  intro fn
  have found : (enter h r fn).objects r.bigintProto = some c := live
  exact (Prototype.object_unbox found).mpr ⟨rfl,by rw [no]⟩

theorem effect_method (signed : Bool) :
    effect δ r (Width.method signed) recv args =
      Width.effect δ r signed (argument args 0) (argument args 1) := by
  cases signed <;> rfl

/-- Public calls with computed operands. Both effects are required, even at
width zero. The result is characterized by its range and congruence. -/
theorem Installed.width (installed : Installed r h) (signed : Bool)
    (first : ∀ fn, Width.index (ecmaDispatch caller opts host policy) r (argument args 0)
      (enter h r fn) (enter mid r fn) (.ok w))
    (second : ∀ fn, Width.integer (ecmaDispatch caller opts host policy) r (argument args 1)
      (enter mid r fn) (enter final r fn) (.ok z))
    (same : final.contexts = h.contexts) (fits : Width.Fits signed w z k) :
    Public (ecmaDispatch caller opts host policy) r h (Width.method signed) recv args final
      (.ok (.bigint k)) := by
  refine installed.ok (fun fn => ?_) same
  rw [effect_method]
  exact Width.normal.mpr ⟨_,_,_,_,first fn,second fn,fits,rfl⟩

end Ecma262.Runtime.BigIntAudit
