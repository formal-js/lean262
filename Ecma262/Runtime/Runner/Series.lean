module

public import Ecma262.Runtime.Runner.Frontend
public import Ecma262.Runtime.Conventions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Series

/-- Each library is a separate Script. Stop on any non-normal completion.
This avoids sharing directive prologues or declaration instantiation. -/
def load (r : Realm) : List SourceText → Program Bool
  | [] => .done true
  | src :: rest => do
    match ← script r src with
    | .ok (.normal _) => load r rest
    | _ => return false

def lastScript (r : Realm) (text : SourceText) (ready : Bool) :
    Program (Option (ParseResult Completion)) := do
  if ready then return some (← script r text)
  else return none

def prepare (p : RealmLayout.Policies) (libraries : List SourceText)
    (parseBudget fuel : Nat) :=
  let r := RealmLayout.realm p
  let host := isolatedHost p.agentSignifier p.agentCanSuspend
  follow (withReader (startRealm r host fuel) (chartReader parseBudget))
    fuel (fun _ => load r libraries) (frames r host)

abbrev Setup (p : RealmLayout.Policies) (libraries : List SourceText) :=
  Search (Runs (dispatch (RealmLayout.realm p) (isolatedHost p.agentSignifier p.agentCanSuspend))
      empty (do initializeHostDefinedRealm (RealmLayout.realm p)
                load (RealmLayout.realm p) libraries))

def run (p : RealmLayout.Policies) (libraries : List SourceText)
    (setup : Setup p libraries)
    (text : SourceText) (fuel : Nat) :=
  let r := RealmLayout.realm p
  let host := isolatedHost p.agentSignifier p.agentCanSuspend
  Waiters.checkRuns (δ := dispatch r host) rfl <|
    follow setup fuel (lastScript r text) (frames r host)

inductive NormalScripts (δ : Dispatch) (r : Realm) :
    Heap → List SourceText → Heap → Prop where
  | nil : NormalScripts δ r h [] h
  | cons : Runs δ h (script r src) mid (.ok (.ok (.normal x))) →
      NormalScripts δ r mid rest final → NormalScripts δ r h (src :: rest) final

theorem split {p : Program α} {k : α → Program β}
    (run : Runs δ h (Program.bind p k) final (.ok x)) :
    ∃ mid y, Runs δ h p mid (.ok y) ∧ Runs δ mid (k y) final (.ok x) := by
  rcases Conventions.question_iff.mp run with ok | ⟨_,_,eq⟩
  · exact ok
  · contradiction

theorem load_iff : Runs δ h (load r libs) final (.ok true) ↔
    NormalScripts δ r h libs final := by
  induction libs generalizing h with
  | nil =>
    rw [load]
    constructor
    · intro run; cases run; exact .nil
    · intro ok; cases ok; exact .done
  | cons src rest ih =>
    rw [load]
    constructor
    · intro run
      obtain ⟨mid,out,one,tail⟩ := split run
      cases out with
      | error => cases tail
      | ok v =>
        cases v <;> try cases tail
        exact .cons one (ih.mp tail)
    · intro ok
      cases ok with
      | cons first more => exact first.bind_normal (ih.mpr more)

/-- A conservative filter for synchronous tests. Even handled rejection
notifications or earlier wait operations require a separate review. -/
def synchronous (h : Heap) : Bool :=
  h.promiseJobs.isEmpty && h.cleanupJobs.isEmpty && h.waitTimeouts.isEmpty &&
  h.rejectionEvents.isEmpty && h.dynamicRequests.isEmpty && h.loadRequests.isEmpty &&
  h.cleanupErrors.isEmpty && h.waitCount == 0

theorem synchronous_iff : synchronous h = true ↔
    h.promiseJobs = [] ∧ h.cleanupJobs = [] ∧ h.waitTimeouts = [] ∧
    h.rejectionEvents = [] ∧ h.dynamicRequests = [] ∧ h.loadRequests = [] ∧
    h.cleanupErrors = [] ∧ h.waitCount = 0 := by
  simp [synchronous,and_assoc]

inductive Status where
  | normal | pending | syntaxError | threw | unexpected | failed (why : String)

def classify {rel : Heap → Outcome (Option (ParseResult Completion)) → Prop}
    (s : Search rel) : Status :=
  match s with
  | .error why => .failed why
  | .ok ⟨_,.ok (some (.error _)),_,_⟩ => .syntaxError
  | .ok ⟨h,.ok (some (.ok (.normal _))),_,_⟩ =>
    if synchronous h then .normal else .pending
  | .ok ⟨_,.ok (some (.ok (.throw _))),_,_⟩
  | .ok ⟨_,.error (.thrown _),_,_⟩ => .threw
  | _ => .unexpected

/-- A final result requires normal completion of *every* preceding
Script in order, in the same realm. The execution witness covers
initialization, the entire prefix, and the last Script together. -/
def Certified (p : RealmLayout.Policies) (libs : List SourceText) (text : SourceText)
    (final : Heap) (result : ParseResult Completion) : Prop :=
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ initial ready,
      Runs δ empty (initializeHostDefinedRealm r) initial (.ok ()) ∧
      NormalScripts δ r initial libs ready ∧
      Runs δ ready (script r text) final (.ok result) ∧
      ∃ (full : Runs δ empty
        (Program.bind (do initializeHostDefinedRealm r; load r libs) (lastScript r text))
        final (.ok (some result))) (w : Memory.ExecutionWitness (Waiters.execution p.agentSignifier final)),
      Nonempty (Memory.CompletedRuns w (Memory.Platform.ofSettings δ.host.agent)
        (Single.runs (Single.pack full)))

abbrev Derivation (p : RealmLayout.Policies) (libs : List SourceText) (text : SourceText)
    (final : Heap) (answer : Outcome (Option (ParseResult Completion))) :=
  let r := RealmLayout.realm p
  let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
  Runs δ empty (Program.bind (do initializeHostDefinedRealm r; load r libs) (lastScript r text))
    final answer ∧ Waiters.Verified δ.host.agentSignifier δ.host.agentCanSuspend final

variable {p : RealmLayout.Policies} {libs : List SourceText} {text : SourceText}
  {setup : Setup p libs} {fuel : Nat} {result : ParseResult Completion}

theorem certified (evidence : Derivation p libs text final (.ok (some result))) :
    Certified p libs text final result := by
  obtain ⟨full,verified⟩ := evidence
  obtain ⟨ready,flag,prior,last⟩ := split full
  obtain ⟨initial,_,init,libraries⟩ := split prior
  cases flag with
  | false => cases last
  | true =>
    obtain ⟨post,answer,test,done⟩ := split last
    cases done
    exact ⟨initial,ready,init,load_iff.mp libraries,test,full,_,⟨verified.completed full⟩⟩

theorem run_sound (success : normal (run p libs setup text fuel) = some (some result)) :
    ∃ final, Certified p libs text final result := by
  obtain ⟨final,run⟩ := normal_sound success
  exact ⟨final,certified run⟩

/-- Project the actual heap, rather than an arbitrary witness satisfying
the same relation. This matters for nondeterministic initialization. -/
def Returned {rel : Heap → Outcome α → Prop} (s : Search rel) (h : Heap)
    (out : Outcome α) : Prop := ∃ supply proof, s = .ok ⟨h,out,supply,proof⟩

theorem checked_result {δ : Dispatch} {q : Program α}
    {search : Search (Runs δ empty q)} {iso : δ.host.isolatedWaiters = true}
    (ok : Returned (Waiters.checkRuns iso search) final out) :
    Returned search final out := by
  obtain ⟨s,pr,eq⟩ := ok
  cases search with
  | error => contradiction
  | ok a =>
    simp only [Waiters.checkRuns,Waiters.checked,Bind.bind,Except.bind] at eq
    split at eq <;> cases eq
    exact ⟨_,_,rfl⟩

theorem follow_result {δ : Dispatch} {q : Program α} {k : α → Program β}
    {search : Search (Runs δ empty q)} {fs : Frames δ}
    (ok : Returned (follow search fuel k fs) final (.ok answer)) :
    ∃ ready value, Returned search ready (.ok value) ∧ Runs δ ready (k value) final (.ok answer) := by
  obtain ⟨s,pr,eq⟩ := ok
  cases search with
  | error => contradiction
  | ok a =>
    obtain ⟨h,out,next,proof⟩ := a
    cases out with
    | error => simp [follow,Bind.bind,Except.bind,pure,Except.pure] at eq
    | ok v =>
      cases he : evaluateWith δ fs fuel next h (k v) with
      | error =>
        simp [follow,Bind.bind,Except.bind,he] at eq
      | ok ans =>
        obtain ⟨f,o,ns,run⟩ := ans
        simp [follow,Bind.bind,Except.bind,he,pure,Except.pure] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨_,_,⟨_,_,rfl⟩,run⟩

private theorem pass_result {rel : Heap → Outcome (Option (ParseResult Completion)) → Prop}
    {s : Search rel} (success : classify s = .normal) :
    ∃ h v, synchronous h = true ∧ Returned s h (.ok (some (.ok (.normal v)))) := by
  unfold classify at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  exact ⟨_,_,by assumption,_,_,rfl⟩

theorem pass_sound (success : classify (run p libs setup text fuel) = .normal) :
    ∃ final v, synchronous final = true ∧ Certified p libs text final (.ok (.normal v)) := by
  obtain ⟨final,v,quiet,_,evidence,_⟩ := pass_result success
  exact ⟨final,v,quiet,certified evidence⟩

theorem snapshot (success : classify (run p libs setup text fuel) = .normal) :
    ∃ ready final v, Returned setup ready (.ok true) ∧ synchronous final = true ∧
      Runs (dispatch (RealmLayout.realm p) (isolatedHost p.agentSignifier p.agentCanSuspend)) ready
        (script (RealmLayout.realm p) text) final (.ok (.ok (.normal v))) := by
  obtain ⟨final,v,quiet,got⟩ := pass_result success
  unfold run at got
  obtain ⟨ready,flag,saved,last⟩ := follow_result (checked_result got)
  cases flag with
  | false => cases last
  | true =>
    obtain ⟨_,_,test,done⟩ := split last
    cases done
    exact ⟨ready,final,v,saved,quiet,test⟩

/-- Two successful tests started from the identical proven heap, even
if the setup program admitted other legal allocation choices. -/
theorem independent {other : SourceText} {budget : Nat}
    (first : classify (run p libs setup text fuel) = .normal)
    (second : classify (run p libs setup other budget) = .normal) :
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ ready h₁ h₂ v₁ v₂, Returned setup ready (.ok true) ∧
      Runs δ ready (script r text) h₁ (.ok (.ok (.normal v₁))) ∧
      Runs δ ready (script r other) h₂ (.ok (.ok (.normal v₂))) := by
  obtain ⟨ready,h₁,v₁,saved,_,one⟩ := snapshot first
  obtain ⟨ready',h₂,v₂,saved',_,two⟩ := snapshot second
  obtain ⟨_,_,eq⟩ := saved'
  have same : ready = ready' := by
    obtain ⟨_,_,eq'⟩ := saved
    cases eq'.symm.trans eq
    rfl
  subst ready'
  exact ⟨_,_,_,_,_,saved,one,two⟩

end Ecma262.Runtime.Runner.Series
