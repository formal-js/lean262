module

public import Ecma262.Runtime.Runner.Series

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Series.Negative

/-- Test262 runtime negatives require the constructor name of the
uncaught exception. Use ECMAScript Get, including inherited properties,
rather than inspecting an internal error tag. -/
def inspect (expected : JSString) (answer : Option (ParseResult Completion)) :
    Program Bool := do
  let some (.ok (.throw (.object err))) := answer | return false
  let .object ctor ← get err (key "constructor") | return false
  let .string name ← get ctor (key "name") | return false
  if name = expected then return true else return false

def run (p : RealmLayout.Policies) (libraries : List SourceText)
    (setup : Setup p libraries) (text : SourceText) (expected : JSString) (fuel : Nat) :=
  let r := RealmLayout.realm p
  let host := isolatedHost p.agentSignifier p.agentCanSuspend
  let search := follow setup fuel (lastScript r text) (frames r host)
  Waiters.checkRuns (δ := dispatch r host) rfl <|
    follow search fuel (inspect expected) (frames r host)

variable {p : RealmLayout.Policies} {libs : List SourceText} {text : SourceText}
  {setup : Setup p libs} {fuel : Nat} {expected : JSString}

theorem inspected (ok : Runs δ h (inspect expected answer) f (.ok true)) :
    ∃ err ctor mid, answer = some (.ok (.throw (.object err))) ∧
      Runs δ h (get err (key "constructor")) mid (.ok (.object ctor)) ∧
      Runs δ mid (get ctor (key "name")) f (.ok (.string expected)) := by
  unfold inspect at ok
  split at ok <;> try solve | cases ok
  obtain ⟨mid,x,read,tail⟩ := split ok
  split at tail <;> try solve | cases tail
  obtain ⟨final,y,name,done⟩ := split tail
  split at done <;> try solve | cases done
  split at done <;> try solve | cases done
  rename_i same
  subst expected
  cases done
  exact ⟨_,_,_,rfl,read,name⟩

inductive Verdict where
  | matched | mismatch | pending | abrupt | failed (reason : String)

def classify {rel : Heap → Outcome Bool → Prop} : Search rel → Verdict
  | .error why => .failed why
  | .ok ⟨h,.ok true,_,_⟩ => if synchronous h then .matched else .pending
  | .ok ⟨_,.ok false,_,_⟩ => .mismatch
  | .ok ⟨_,.error _,_,_⟩ => .abrupt

private theorem matched {rel : Heap → Outcome Bool → Prop} {s : Search rel}
    (success : classify s = .matched) :
    ∃ final, synchronous final = true ∧ Returned s final (.ok true) := by
  unfold classify at success
  split at success <;> try contradiction
  split at success <;> try contradiction
  exact ⟨_,by assumption,_,_,rfl⟩

/-- A match witnesses an actual run-time throw, after successful
parsing. Neither a parse rejection nor an exception generated while
reading the constructor can establish this result. -/
theorem match_sound (success : classify (run p libs setup text expected fuel) = .matched) :
    let r := RealmLayout.realm p
    let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
    ∃ ready thrown mid final err ctor, Returned setup ready (.ok true) ∧
      Runs δ ready (script r text) thrown (.ok (.ok (.throw (.object err)))) ∧
      Runs δ thrown (get err (key "constructor")) mid (.ok (.object ctor)) ∧
      Runs δ mid (get ctor (key "name")) final (.ok (.string expected)) ∧
      synchronous final = true ∧ Waiters.Verified δ.host.agentSignifier δ.host.agentCanSuspend final := by
  obtain ⟨final,idle,got⟩ := matched success
  unfold run at got
  obtain ⟨thrown,answer,scriptRun,observed⟩ := follow_result (checked_result got)
  obtain ⟨err,ctor,mid,rfl,read,name⟩ := inspected observed
  obtain ⟨ready,flag,saved,last⟩ := follow_result scriptRun
  obtain ⟨_,⟨_,verified⟩,_⟩ := got
  cases flag with
  | false => cases last
  | true =>
    obtain ⟨_,_,test,done⟩ := Series.split last
    cases done
    exact ⟨_,_,_,_,_,_,saved,test,read,name,idle,verified⟩

end Ecma262.Runtime.Runner.Series.Negative
