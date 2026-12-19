module

public import Ecma262.Runtime.WeakContinuity.Extended.Commands
public import Ecma262.Runtime.Recording

@[expose] public section

namespace Ecma262.Runtime.WeakContinuity
open WeakConstructors WeakModel WeakProcessing

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- A proof-carrying execution fragment. Sequencing and nested method
calls take their real continuations. Each raw write is checked at the
point where it executes. Public calls admit both normal and abrupt
outcomes via the dispatch inversion theorem. -/
inductive Work (δ : Dispatch) : {α : Type} → Heap → Program α → Heap → Outcome α → Prop
  | nested (ran : Recording.Runs @Extended.emit δ h p f out effects)
      (permitted : Extended.Authorized effects) : Work δ h p f out
  | done : Work δ h (.endWith out) h out
  | step (cmd : Executes δ h op mid response) (permitted : Atomic h op)
      (tail : Work δ mid (k response) f out) : Work δ h (.step op k) f out
  | invoke (found : h.objects o = some c) (entry : δ.body h.contexts o c method = some body)
      (nested : Work δ h body mid response) (tail : Work δ mid (k response) f out) :
      Work δ h (.step (.invoke o method) k) f out
  | bind (first : Work δ h p mid (.ok x)) (rest : Work δ mid (k x) f out) :
      Work δ h (Program.bind p k) f out
  | abrupt (first : Work δ h p f (.error e)) :
      Work δ h (Program.bind p k) f (.error e)
  | capture (first : Work δ h p f out) : Work δ h p.capture f (.ok out)
  | publicCall (dispatch : δ = ecmaDispatch initial opts host policy)
      (entry : Method r h fn) (run : Runs δ h (call (.object fn) recv args) f out) :
      Work δ h (call (.object fn) recv args) f out
  | register (found : h.objects o = some c) (slot : c.finalization = some slots)
      (run : Runs δ h (finalizationRegister (.object o) target held token) f out) :
      Work δ h (finalizationRegister (.object o) target held token) f out
  | unregister (found : h.objects o = some c) (slot : c.finalization = some slots)
      (run : Runs δ h (finalizationUnregister (.object o) token) f out) :
      Work δ h (finalizationUnregister (.object o) token) f out

variable {δ : Dispatch} {h m f : Heap} {r initial : Realm}
    {fn o : ObjectId} {c : Cell} {v : Value} {s : Option Value}
variable {p : Program α} {out : Outcome α}

theorem Work.runs (work : Work δ h p f out) : Runs δ h p f out := by
  induction work with
  | nested ran _ => exact ran.erase
  | done => exact .done
  | step cmd _ _ ih => exact .step cmd ih
  | invoke found body _ _ call tail => exact .step (.invoke found body call) tail
  | bind _ _ first rest => exact first.bind_normal rest
  | abrupt _ first => exact first.bind_abrupt
  | capture _ first => exact first.capture
  | publicCall _ _ run | register _ _ run | unregister _ _ run => exact run

theorem Work.frame (work : Work δ h p f out) : Frame h f := by
  induction work with
  | nested ran permitted => exact Extended.preserved ran permitted
  | done => exact .keep fun found => found
  | step cmd permitted _ ih => exact (Frame.atomic cmd permitted).trans ih
  | invoke _ _ _ _ inner tail | bind _ _ inner tail => exact inner.trans tail
  | capture _ ih | abrupt _ ih => exact ih
  | publicCall eq entry run =>
    subst δ
    exact .keep ((ordinary entry).mp run).existing
  | register found slot run =>
    have result := (register_iff found slot).mp run
    split at result <;> obtain ⟨rfl,_⟩ := result
    · exact .edit found (.registry _)
    · exact .keep fun x => x
  | unregister found slot run =>
    have result := (unregister_iff found slot).mp run
    split at result
    · split at result <;> obtain ⟨rfl,_⟩ := result
      · exact .keep fun x => x
      · exact .edit found (.registry _)
    obtain ⟨rfl,_⟩ := result
    exact .keep fun x => x

theorem Work.issue {op : Command α} (cmd : Executes δ h op f out) (permitted : Atomic h op) :
    Work δ h (.issue op) f out := .step cmd permitted .done

/-- The actual path used by [[DefineOwnProperty]], [[Delete]], and
[[PreventExtensions]] when the underlying object is ordinary. -/
theorem Work.saved (found : h.objects o = some c) (change : Bool × Ordinary) :
    Work δ h (saveChange o c change)
      (if change.1 then h.set o {c with base := change.2} else h) (.ok change.1) := by
  rcases change with ⟨_|_,base⟩
  · exact .done
  · refine .step (.write found) ?_ .done
    exact ⟨_,found,.properties _ _⟩

end Ecma262.Runtime.WeakContinuity
