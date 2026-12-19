module

public import Ecma262.Runtime.StandardConstructors.Primitives
public import Ecma262.Runtime.ArgumentAudit.Completion

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

private def StackChange (h after : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .replaceContexts frames, out => after = {h with contexts := frames} ∧ out = .ok ()
  | _, _, _ => True

private theorem stack_change {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd final out) :
    StackChange h final cmd out := by
  cases step <;> first | exact True.intro | exact ⟨rfl,rfl⟩

theorem active_iff {p : Program α} {out : Outcome α} :
    Runs δ h (active r k p) final out ↔
    ∃ last, Runs δ (inside h r k) (exposeThrow r p) last out ∧ final = restore h last := by
  constructor
  · intro run
    cases run with
    | step cmd rest =>
      obtain ⟨eq,rfl⟩ := EnvironmentRecords.evidence cmd
      cases eq
      cases rest with
      | step push tail =>
        obtain ⟨rfl,rfl⟩ := stack_change push
        let after (result : Outcome α) : Program α := do
          Program.issue (.replaceContexts h.contexts)
          Program.endWith result
        change Runs δ (inside h r k) (Program.bind (exposeThrow r p).capture after) final out at tail
        obtain ⟨u,result,read,close⟩ := Conventions.steps_iff.mp tail
        obtain ⟨answer,rfl,ran⟩ := ArgumentAudit.captured read
        change Runs δ u (after answer) final out at close
        cases close with
        | step pop done =>
          obtain ⟨rfl,rfl⟩ := stack_change pop
          cases done
          exact ⟨_,ran,rfl⟩
  · rintro ⟨_,run,rfl⟩
    exact withContext_restores _ h _ _ _ _ run

theorem active_ok {p : Program α} {v : α} :
    Runs δ h (active r k p) final (.ok v) ↔
    ∃ last, Runs δ (inside h r k) p last (.ok v) ∧ final = restore h last := by
  rw [active_iff]
  constructor
  · rintro ⟨u,run,rfl⟩
    unfold exposeThrow at run
    rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Conventions.steps_iff] at run
    obtain ⟨_,_,first,last⟩ := run
    obtain ⟨answer,rfl,ran⟩ := ArgumentAudit.captured first
    cases answer with
    | ok result => cases last; exact ⟨_,ran,rfl⟩
    | error e =>
      change Runs δ _ (Program.bind (thrownValue r e) fun x => .fail (.thrown x)) _ _ at last
      rcases Conventions.question_iff.mp last with ⟨_,_,_,bad⟩|⟨_,_,bad⟩
      · cases bad
      · contradiction
  · rintro ⟨_,run,rfl⟩
    exact ⟨_,run.expose_normal r,rfl⟩

/-- All completions of new BigInt and the construction step of
super(), even when the arguments contain observable conversions. -/
theorem Installed.bigint_iff (live : Installed r h .bigint) (args : List Value)
    (target : ObjectId) {out : Outcome ObjectId} :
    Runs (ecmaDispatch caller opts host policy) h (construct r.bigintConstructor args (some target)) final out ↔
      ∃ err, h.objects err = none ∧
        final = h.set err (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object err)) := by
  refine (live.construct_iff args target).trans ?_
  rw [active_iff]
  constructor
  · rintro ⟨u,run,rfl⟩
    change Runs _ _ (Program.bind (thrownValue r (.fault .typeError))
      (fun err => .fail (.thrown err))) _ _ at run
    simp only [thrownValue,Bind.bind,Program.bind_assoc] at run
    rw [Conventions.question_iff] at run
    rcases run with ⟨_,_,first,last⟩|⟨_,bad,_⟩
    · obtain ⟨_,free,rfl,eq⟩ := ArrayInstances.alloc_iff.mp first
      cases eq
      cases last
      exact ⟨_,free,rfl,rfl⟩
    · obtain ⟨_,_,_,eq⟩ := ArrayInstances.alloc_iff.mp bad
      contradiction
  · rintro ⟨err,free,rfl,rfl⟩
    exact ⟨_,Runs.expose_fault r (show Runs (ecmaDispatch caller opts host policy)
      (inside h r .bigint) (create r target args .bigint) (inside h r .bigint)
      (.error (.fault .typeError)) from .done) (o := err) free,rfl⟩

private theorem normal {p : Program α} {f : α → Value} {v : Value} :
    Runs δ h (Program.bind p fun a => .done (f a)) final (.ok v) ↔
      ∃ a, Runs δ h p final (.ok a) ∧ v = f a := by
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,first,tail⟩|⟨_,_,bad⟩)
    · cases tail; exact ⟨_,first,rfl⟩
    · contradiction
  · rintro ⟨_,first,rfl⟩
    exact .inl ⟨_,_,first,.done⟩

def bigInput (r : Realm) (v : Value) : Program Int := do
  let primitive ← interpret (toPrimitive r.options v .number)
  if let .number n := primitive.val then return ← interpret (numberToBigInt n)
  interpret (toBigInt r.options primitive.val)

def clockString (r : Realm) : Program JSString := do
  LocalDateFn.toDateString r (← dateNow)

/-- Conversion effects, including user code, precede creation of the
primitive result. All receivers are ignored. -/
def Conversion (δ : Dispatch) (r : Realm) (k : Kind) (args : List Value)
    (h final : Heap) (v : Value) : Prop :=
  match k with
  | .number => ∃ n, Runs δ h (numberInput r args) final (.ok n) ∧ v = .number n
  | .string => ∃ s, Runs δ h (stringInput r true args) final (.ok s) ∧ v = .string s
  | .bigint => ∃ z, Runs δ h (bigInput r (argument args 0)) final (.ok z) ∧ v = .bigint z
  | .date => ∃ text, Runs δ h (clockString r) final (.ok text) ∧ v = .string text
  | .array => ∃ obj, Runs δ h (arrayConstructor r r.arrayConstructor none args) final (.ok obj) ∧ v = .object obj

theorem conversion_iff (r : Realm) (k : Kind) (args : List Value) :
    Runs δ h (convert r args k) final (.ok v) ↔ Conversion δ r k args h final v := by
  cases k <;> first | exact normal | skip
  case bigint =>
    have eq : convert r args .bigint = Program.bind (bigInput r (argument args 0)) (fun n => .done (.bigint n)) := by
      simp only [convert,bigInput,Bind.bind,Program.bind_assoc]
      congr 1;funext p
      cases p.val <;> rfl
    rw [eq]
    exact normal
  case date =>
    have eq : convert r args .date = Program.bind (clockString r) (fun s => .done (.string s)) := by
      simp only [convert,clockString,Bind.bind,Program.bind_assoc];rfl
    rw [eq]
    exact normal

theorem Installed.call_ok (live : Installed r h k) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object (k.ctor r)) recv args)
      final (.ok v) ↔ ∃ after, Conversion (ecmaDispatch caller opts host policy)
        r k args (inside h r k) after v ∧ final = restore h after := by
  rw [live.call_iff,active_ok]
  simp only [conversion_iff]

end Ecma262.Runtime.StandardConstructors
