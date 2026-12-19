module

public import Ecma262.Runtime.Runner.Series.Realms.Registration
public import Ecma262.Runtime.Runner.Series.Source

@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Realms
open HostLayer.Builtins
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : RealmLayout.Policies} {δ : Dispatch} {h f : Heap}
  {r : Realm} {text : JSString} {out : Outcome Value}

def Meaning (δ : Dispatch) (r : Realm) (source : JSString) (h f : Heap)
    (out : Outcome Value) : Prop :=
  (∃ errors, Runs δ h (parseScript r (.string source)) f (.ok (.error errors)) ∧
    out = .error (.thrown (.object errors.first))) ∨
  (∃ value, Evaluated δ r h (.string source) f (.normal (some value)) ∧ out = .ok value) ∨
  (∃ value, Evaluated δ r h (.string source) f (.throw value) ∧ out = .error (.thrown value)) ∨
  (∃ error, Runs δ h (script r (.string source)) f (.error error) ∧ out = .error error)

/-- Parsing and execution of a host-supplied String happen as a new Script
in the method's realm. A syntax error reports the first diagnostic object.
A thrown ECMAScript value passes through unchanged. -/
theorem eval_iff : Runs δ h (eval r text) f out ↔ Meaning δ r text h f out := by
  unfold eval
  rw [show Bind.bind = @Program.bind (ParseResult Completion) Value from rfl,
      Conventions.question_iff]
  constructor
  · rintro (⟨a,res,ran,last⟩|abrupt)
    · cases res with
      | error es =>
        cases last
        obtain ⟨_,answer,parsed,rest⟩ := Series.split ran
        cases answer with
        | error => cases rest; exact .inl ⟨_,parsed,rfl⟩
        | ok =>
          obtain ⟨_,_,_,done⟩ := Series.split rest
          cases done
      | ok comp =>
        cases comp with
        | normal value =>
          cases value with
          | none => exact (HostLayer.impossible last).elim
          | some value =>
            cases last
            exact .inr (.inl ⟨value,evaluated_iff.mp ran,rfl⟩)
        | throw value =>
          cases last
          exact .inr (.inr (.inl ⟨value,evaluated_iff.mp ran,rfl⟩))
        | _ => exact (HostLayer.impossible last).elim
    · exact .inr (.inr (.inr abrupt))
  · rintro (⟨es,parse,rfl⟩|⟨value,ran,rfl⟩|⟨value,ran,rfl⟩|abrupt)
    · exact .inl ⟨f,.error es,parse.bind_normal .done,.done⟩
    · exact .inl ⟨f,.ok (.normal (some value)),evaluated_iff.mpr ran,.done⟩
    · exact .inl ⟨f,.ok (.throw value),evaluated_iff.mpr ran,.done⟩
    · exact .inr abrupt

theorem eval_normal {value : Value} :
    Runs δ h (eval r text) f (.ok value) ↔
      Evaluated δ r h (.string text) f (.normal (some value)) := by
  rw [eval_iff]
  simp [Meaning]

theorem eval_restores {value : Value} (run : Runs δ h (eval r text) f (.ok value)) :
    f.contexts = h.contexts := (eval_normal.mp run).restores

theorem eval_dispatch (p : RealmLayout.Policies) (r : Realm) (o : ObjectId)
    (stack : ContextStack) (m : Method α) :
    (host p).methods stack o (evalDefinition r).cell m =
      (evalDefinition r).method o (evalDefinition r).cell m := rfl

theorem detach_dispatch (p : RealmLayout.Policies) (r : Realm) (o : ObjectId)
    (stack : ContextStack) (m : Method α) :
    (host p).methods stack o (detachDefinition r).cell m =
      (detachDefinition r).method o (detachDefinition r).cell m := rfl

theorem create_dispatch (p : RealmLayout.Policies) (r : Realm) (o : ObjectId)
    (stack : ContextStack) (m : Method α) :
    (host p).methods stack o (cell r) m =
      (definition p r).method o (cell r) m := rfl

end Ecma262.Runtime.Runner.Series.Realms
