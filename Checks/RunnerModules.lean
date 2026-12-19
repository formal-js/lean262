import Ecma262.Runtime.Runner.Modules

namespace Checks.RunnerModules
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Runner Ecma262.Runtime.Runner.Modules

set_option maxRecDepth 8192

def units : List UnitSource :=
  [⟨lit "main",lit "import {x} from 'd';export default x+2;",false⟩,
   ⟨lit "d",lit "export const x=40;",false⟩,
   ⟨lit "data",lit "{\"x\":42}",true⟩]

theorem static_dynamic_identity (r : Realm) (origin : ImportReferrer) (data : Option Nat) :
    (Modules.host r units).loadImportedModule origin ⟨lit "d",[]⟩ data =
      .done (some (.ok ⟨1⟩)) := rfl

theorem json_identity (r : Realm) (origin : ImportReferrer) (data : Option Nat) :
    (Modules.host r units).loadImportedModule origin ⟨lit "data",[⟨lit "type",lit "json"⟩]⟩ data =
      .done (some (.ok ⟨2⟩)) := rfl

theorem host_request (r : Realm) (h : Heap) (origin : ImportReferrer) :
    Executes (Runner.dispatch r (Modules.host r units)) h
      (.hostLoadImportedModule origin ⟨lit "d",[]⟩ none) h (.ok (some (.ok ⟨1⟩))) :=
  .hostLoadImportedModule .done

theorem observed {p : RealmLayout.Policies} {entry : JSString} {graph : List UnitSource}
    {inspect : ObjectId → Program α} {answer : α}
    (ok : normal (Modules.run p entry graph inspect parseBudget fuel jobLimit) = some answer) :
    let r := RealmLayout.realm p
    let δ := Runner.dispatch r (Modules.host r graph)
    ∃ h h' final m promise jobs,
      Runs δ Runner.empty (do initializeHostDefinedRealm r; launch r entry graph) h (.ok (m,promise)) ∧
      Drained δ (fun _ => r) r h jobs h' ∧ h'.contexts = [] ∧ h'.promiseJobs = [] ∧
      Runs δ h' (observe r m promise inspect) final (.ok answer) := by
  obtain ⟨_,trace,_⟩ := normal_sound ok
  cases trace with
  | complete start jobs stop =>
    exact ⟨_,_,_,_,_,_,start,jobs,jobs.ends.1,jobs.ends.2,stop⟩

theorem empty_prototype (root : ObjectId) (base : Ordinary) (endOfChain : base.prototype = none) :
    (guardAt (fun _ => some ⟨base,false⟩) root 1).map Subtype.val =
      some (.watch root []) := by
  cases base
  simp only at endOfChain
  subst_vars
  rfl

theorem unreachable_root : guardAt (fun _ => none) root fuel = none := by
  cases fuel <;> rfl

end Checks.RunnerModules
