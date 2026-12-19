module

public import Ecma262.Runtime.StringAudit.Delegation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords OperatorsAudit
open PromiseAudit (entered active Code)
open SubstitutionAudit (rendered rendered_iff)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {δ : Dispatch} {h f : Heap} {fn : ObjectId} {role : Role}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv : Value} {args : List Value} {out : Outcome Value}

local notation "dispatch" => ecmaDispatch caller opts host policy

private def changeStack (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.replaceContexts cs,out => f = {h with contexts := cs} ∧ out = .ok ()
  | _,_,_ => True

private theorem changed {cmd : Command α} (exec : Executes δ h cmd f x) :
    changeStack h f cmd x := by
  cases exec <;> try exact True.intro
  exact ⟨rfl,rfl⟩

/-- A public completion entails a completion of the underlying method.
In particular, if there is no valid witness for the resulting String,
the builtin call cannot complete by inventing an abrupt completion. -/
theorem completed {p : Program Value} (ran : Runs δ h (active r fn p) f out) :
    ∃ last answer, Runs δ (entered r fn h) p last answer ∧
      (∀ v, answer = .ok v → out = .ok v ∧ f = {last with contexts := h.contexts}) := by
  cases ran with
  | step cmd tail =>
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence cmd
    cases tail with
    | step cmd tail =>
      obtain ⟨rfl,rfl⟩ := changed cmd
      change Runs δ _ (Program.bind (exposeThrow r p).capture (fun result =>
        Program.bind (Program.issue (.replaceContexts _))
          (fun _ => .endWith result))) f out at tail
      obtain ⟨last,_,captured,rest⟩ := Conventions.steps_iff.mp tail
      obtain ⟨_,rfl,body⟩ := JobCallback.uncapture captured
      unfold exposeThrow at body
      obtain ⟨mid,_,inner,finish⟩ := Conventions.steps_iff.mp body
      obtain ⟨answer,rfl,ran⟩ := JobCallback.uncapture inner
      refine ⟨_,_,ran,?_⟩
      rintro v rfl
      cases finish
      cases rest with
      | step cmd tail =>
        obtain ⟨rfl,rfl⟩ := changed cmd
        cases tail
        exact ⟨rfl,rfl⟩

theorem public_value {v : Value} (installed : Code r h fn role.code)
    (effect : run dispatch (role.program r recv args) = success v) :
    Runs dispatch h (call (.object fn) recv args) f out ↔ f = h ∧ out = .ok v := by
  rw [installed.call_iff,role.entry]
  constructor
  · intro ran
    obtain ⟨last,answer,inner,restore⟩ := completed ran
    change run _ _ _ _ _ at inner
    rw [effect] at inner
    obtain ⟨rfl,rfl⟩ := inner
    exact ⟨(restore v rfl).2,(restore v rfl).1⟩
  · rintro ⟨eq,rfl⟩
    subst f
    apply PromiseAudit.States.active_normal.mpr
    exact ⟨entered r fn h,show run _ _ _ _ _ from by rw [effect]; exact ⟨rfl,rfl⟩,rfl⟩

theorem public_string {us : Units} (installed : Code r h fn role.code)
    (effect : run dispatch (role.program r recv args) = rendered us) :
    Runs dispatch h (call (.object fn) recv args) f out ↔
      f = h ∧ ∃ t : JSString, t.val = us ∧ out = .ok (.string t) := by
  rw [installed.call_iff,role.entry]
  constructor
  · intro ran
    obtain ⟨last,answer,inner,restore⟩ := completed ran
    change run _ _ _ _ _ at inner
    rw [effect] at inner
    obtain ⟨rfl,t,eq,rfl⟩ := rendered_iff.mp inner
    exact ⟨(restore _ rfl).2,t,eq,(restore _ rfl).1⟩
  · rintro ⟨same,t,eq,rfl⟩
    subst f
    apply PromiseAudit.States.active_normal.mpr
    refine ⟨entered r fn h,?_,rfl⟩
    change run _ _ _ _ _
    rw [effect]
    exact rendered_iff.mpr ⟨rfl,t,eq,rfl⟩

theorem numeric_count (r : Realm) (n : Nat) (exactN : n ≤ 2^53) :
    toIntegerOrInfinity r.options (.number (Number.ofInt n)) = .done (.finite n) := by
  obtain ⟨m,eq⟩ := Index.representable n exactN
  rw [Index.exact_integer eq]
  change Eval.done (Extended.finite (Number.finite false m).intForBits) = _
  rw [Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
  rfl

theorem repeat_string (r : Realm) (s : JSString) (n : Nat) (exactN : n ≤ 2^53) :
    run δ (StringFn.repeatString r (.string s) (.number (.ofInt n))) =
      rendered (copies s.val n) := by
  rw [run_repeat,repeated,numeric_count r n exactN]
  change followed (followed (success ()) (fun _ => success s))
    (fun s => followed (success (.finite (n : Int))) (repetition s)) = _
  simp only [followed_success,repetition,show ¬(n : Int) < 0 by omega,ite_false,Int.toNat_natCast]


theorem repeat_result (live : Code r h fn (.stringMethod .«repeat»))
    (s : JSString) (n : Nat) (exactN : n ≤ 2^53) :
    Runs dispatch h (call (.object fn) (.string s) [.number (.ofInt n)]) f out ↔
      f = h ∧ ∃ t : JSString, t.val = copies s.val n ∧ out = .ok (.string t) :=
  public_string (role := .method .«repeat») live (repeat_string r s n exactN)

/-- The largest safe count and the largest representable String are
distinct constraints. For example, two units repeated 2^52 times
exceed the String limit despite a safe count. -/
theorem repeat_exists (live : Code r h fn (.stringMethod .«repeat»))
    (s : JSString) (n : Nat) (exactN : n ≤ 2^53) :
    (∃ last answer, Runs dispatch h (call (.object fn) (.string s) [.number (.ofInt n)]) last answer)
      ↔ s.val.length * n < 2^53 := by
  rw [←copies_length]
  constructor
  · rintro ⟨last,answer,ran⟩
    obtain ⟨_,t,eq,_⟩ := (repeat_result live s n exactN).mp ran
    exact eq ▸ t.property
  · intro bound
    exact ⟨h,_,(repeat_result live s n exactN).mpr ⟨rfl,⟨_,bound⟩,rfl,rfl⟩⟩

theorem concat_result (live : Code r h fn (.stringMethod .concat))
    (s : JSString) (args : List JSString) :
    Runs dispatch h (call (.object fn) (.string s) (args.map Value.string)) f out ↔
      f = h ∧ ∃ t : JSString, t.val = s.val ++ args.flatMap Subtype.val ∧ out = .ok (.string t) :=
  public_string (role := .method .concat) live (literal_concat s args)

theorem well_formed_result (live : Code r h fn (.stringMethod .isWellFormed))
    (s : JSString) (args : List Value) :
    Runs dispatch h (call (.object fn) (.string s) args) f out ↔
      f = h ∧ out = .ok (.boolean (UTF16.wellFormed s)) :=
  public_value (role := .method .isWellFormed) live (run_done _)

theorem repair_result (live : Code r h fn (.stringMethod .toWellFormed))
    (s : JSString) (args : List Value) :
    Runs dispatch h (call (.object fn) (.string s) args) f out ↔
      f = h ∧ out = .ok (.string (UTF16.toWellFormed s)) :=
  public_value (role := .method .toWellFormed) live (run_done _)

theorem lower_result (live : Code r h fn .stringLower) (s : JSString) (args : List Value) :
    Runs dispatch h (call (.object fn) (.string s) args) f out ↔
      f = h ∧ ∃ t : JSString, t.val = DefaultCase.lowerUnits s ∧ out = .ok (.string t) := by
  apply public_string (role := .lower) live
  change run dispatch (Program.bind (buildString (DefaultCase.lowerUnits s)) (fun t => .done (Value.string t))) = _
  rw [run_bind,TemplateAudit.joined]
  exact congrArg (followed _) (funext fun _ => run_done _)

theorem upper_result (live : Code r h fn .stringUpper) (s : JSString) (args : List Value) :
    Runs dispatch h (call (.object fn) (.string s) args) f out ↔
      f = h ∧ ∃ t : JSString, t.val = DefaultCase.upperUnits s ∧ out = .ok (.string t) := by
  apply public_string (role := .upper) live
  change run dispatch (Program.bind (buildString (DefaultCase.upperUnits s)) (fun t => .done (Value.string t))) = _
  rw [run_bind,TemplateAudit.joined]
  exact congrArg (followed _) (funext fun _ => run_done _)

end Ecma262.Runtime.StringAudit
