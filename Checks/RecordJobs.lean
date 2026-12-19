import Checks.Dynamic
import Ecma262.Runtime.Runner.RecordJobs
import Checks.ScheduleAudit

namespace Checks.RecordJobs
open Ecma262 Runtime Runtime.JobSchedule
open Runtime.Runner.RecordJobs
open Checks.ScheduleAudit (host base outer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable (r : Realm)

def realm (i : Nat) : Realm := {r with identity := i,agentSignifier := 11}

def handler := realm r 1
def initial := realm r 0
def dispatch := (host (handler r)).dispatch

def job (id : ScriptOrModule) := {outer (handler r) with origin := some id}

def start (id : ScriptOrModule) : Heap :=
  {base (handler r) with promiseJobs := [job r id]}

def withModule (origin : Realm) :=
  {start r (.module ⟨7⟩) with
    modules := fun (i : ModuleId) =>
      if i = ModuleId.mk 7 then some {realm := origin,code := .defaultExport .undefined} else none}

def run (h : Heap) (limit : Nat := 3) :=
  drain (dispatch r) (Runner.noFrames _) (initial r) 32 limit {} h

theorem missing : run r (start r (.script 3)) =
    .error "missing Script or Module record for Promise job" := by rfl

theorem wrongAgent : run r (withModule r {r with agentSignifier := 12}) =
    .error "origin belongs to another agent" := by rfl

def stackIds (es : List Event) :=
  es.map fun e => e.start.contexts.map fun ctx => ctx.realm.identity
/- The execution tests ask for no host math, power or locale services.
The history theorem and the raw outcome proofs quantify over realms. -/

private def policies : RealmLayout.Policies where
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date := fun _ _ => JSString.empty}
  mathPolicy := ⟨fun _ _ _ => Number.zero,fun a _ _ => Ecma262.Runtime.MathInput.zero_allowed a⟩
  power := fun _ _ => Number.zero
private def testRealm := RealmLayout.realm policies

private def check (h : Heap) (realmId : Nat) (id : ScriptOrModule) : Bool :=
  match run testRealm h with
  | .error _ => false
  | .ok result =>
    stackIds result.events == [[realmId],[realmId],[realmId]] &&
    result.events.all (fun e => decide (e.job.origin = some id)) &&
    result.heap.promiseJobs.isEmpty && result.heap.contexts.isEmpty

#guard check (withModule testRealm (realm testRealm 2)) 2 (.module ⟨7⟩)
#guard check {start testRealm (.script 3) with
  scripts := fun (i : Nat) =>
    if i = 3 then some {realm := realm testRealm 4,code := Grammar.root (Checks.Dynamic.emptyParse {})} else none}
  4 (.script 3)

end Checks.RecordJobs
