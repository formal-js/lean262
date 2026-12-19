module

public import Ecma262.Runtime.HostLayer.Boundary
public import Ecma262.Runtime.SourceRejection
public import Ecma262.Runtime.StandardObjects
public import Ecma262.Runtime.TemplateAudit.History
public import Ecma262.Runtime.RealmLayout

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Fields
open Grammar SourceSuccess

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- The defaults in the normative tables differ. The graph-loading
field belongs to a single LoadRequestedModules operation, independently
of the field of every Module Record it visits. -/
inductive RecordKind where
  | realm | script | module | callback | graph
  deriving DecidableEq

inductive Datum (α : Type u) where
  | empty
  | undefined
  | payload (data : α)
  deriving DecidableEq

def defaultField : RecordKind → Datum α
  | .realm | .module => .undefined
  | .script | .callback | .graph => .empty

/-- Host payloads are external to the language. A supplied handle
indexes the host's table. An absent entry in that table is an
uninterpreted handle and never decodes as a default. -/
def interpret (table : Nat → Option (Datum α)) (kind : RecordKind) : Option Nat → Option (Datum α)
  | none => some (defaultField kind)
  | some n => table n

/-- For any finite list of arbitrary host values, even if they have
no decidable equality, a single table suffices for every record type.
The two distinct specification sentinels may also be passed explicitly. -/
theorem represent (values : List (Datum α)) :
    ∃ table : Nat → Option (Datum α), ∀ kind : RecordKind,
      interpret table kind none = some (defaultField kind) ∧
      ∀ i : Fin values.length, interpret table kind (some i.val) = some (values.get i) := by
  refine ⟨fun i => values[i]?,fun kind => ⟨rfl,fun i => ?_⟩⟩
  exact List.getElem?_eq_getElem i.isLt

variable {δ : Dispatch} {h f mid : Heap} {r : Realm} {id : Nat} {m : ModuleId}
    {token : Option Nat} {opts : ScriptSyntax.Options} {text : SourceText}

theorem realm_layout (p : RealmLayout.Policies) (base : Nat) :
    (RealmLayout.realm p base).hostDefined = p.hostDefined := rfl

/-- Command-indexed inversion also rules out abrupt storage operations.
The host-defined handles are kept in the actual stored records. -/
def Storage (h f : Heap) : {β : Type} → Command β → Outcome β → Prop
  | _, .registerRealm realm, out =>
    h.realms realm.identity = none ∧ f.realms realm.identity = some realm ∧
      f.importHistory (.realm realm.identity) = {} ∧ out = .ok ()
  | _, .newScript script, out =>
    ∃ i, h.scripts i = none ∧ f.scripts i = some script ∧
      f.importHistory (.script i) = {} ∧ out = .ok i
  | _, .newModule x, out => ∃ i, h.modules i = none ∧ f = h.setModule i x ∧ out = .ok i
  | _, .readModule i, out => ∃ x, h.modules i = some x ∧ f = h ∧ out = .ok x
  | _, .writeModule i x, out =>
    (∃ old, h.modules i = some old) ∧ f = h.setModule i x ∧ out = .ok ()
  | _, .newLoadingState x, out =>
    ∃ i, h.loadingStates i = none ∧ f = h.setLoadingState i x ∧ out = .ok i
  | _, .readLoadingState i, out => ∃ x, h.loadingStates i = some x ∧ f = h ∧ out = .ok x
  | _, .writeLoadingState i x, out =>
    (∃ old, h.loadingStates i = some old) ∧ f = h.setLoadingState i x ∧ out = .ok ()
  | _, _, _ => True

theorem storage {cmd : Command β} {out : Outcome β} (step : Executes δ h cmd f out) :
    Storage h f cmd out := by
  cases step <;> try exact True.intro
  case registerRealm => exact ⟨by assumption,by simp,by simp,rfl⟩
  case newScript fresh => exact ⟨_,fresh,by simp,by simp,rfl⟩
  case newModule fresh => exact ⟨_,fresh,rfl,rfl⟩
  case readModule found => exact ⟨_,found,rfl,rfl⟩
  case writeModule found => exact ⟨⟨_,found⟩,rfl,rfl⟩
  case newLoadingState fresh => exact ⟨_,fresh,rfl,rfl⟩
  case readLoadingState found => exact ⟨_,found,rfl,rfl⟩
  case writeLoadingState found => exact ⟨⟨_,found⟩,rfl,rfl⟩

theorem store {cmd : Command β} {out : Outcome β} (work : Runs δ h (Program.issue cmd) f out) :
    Storage h f cmd out := storage (issue_iff.mp work)

/-- A realm registration persists even through arbitrary effects
of the subsequent global setup and host extensions. -/
theorem realm {hooks : RealmHooks} {proto accessors date : Bool}
    (done : Runs δ h (initializeHostDefinedRealm r hooks proto accessors date) f (.ok ())) :
    h.realms r.identity = none ∧ f.realms r.identity = some r ∧
      (f.realms r.identity).map Realm.hostDefined = some r.hostDefined := by
  rw [← StandardObjects.stages_eq] at done
  unfold StandardObjects.stages StandardObjects.prepareGlobal at done
  obtain ⟨before,_,init,more⟩ := bind_ok done
  obtain ⟨after,_,registered,rest⟩ := bind_ok more
  obtain ⟨new,here,_,_⟩ := store registered
  have present : f.realms r.identity = some r := (TemplateAudit.history rest).realms here
  refine ⟨?_,present,by rw [present]; rfl⟩
  cases old : h.realms r.identity with
  | none => rfl
  | some x =>
    have bad : before.realms r.identity = some x := (TemplateAudit.history init).realms old
    rw [new] at bad
    contradiction

theorem parsed_script
    (parsed : Runs δ h (parseScript r text token opts) mid (.ok (.ok id))) :
    ∃ tree, SourceCode.Accepted .script (sourceFeatures r opts) text.pointsOf tree ∧
      mid.scripts id = some ⟨r,tree,token⟩ ∧ mid.importHistory (.script id) = {} ∧
      (∀ {β} {p : Program β} {last out}, Runs δ mid p last out →
        last.scripts id = some ⟨r,tree,token⟩) ∧
      ∀ token', ∃ after, Runs δ h (parseScript r text token' opts) after (.ok (.ok id)) ∧
        after.scripts id = some ⟨r,tree,token'⟩ := by
  unfold parseScript at parsed
  obtain ⟨before,tree,read,written⟩ := bind_ok (reported parsed)
  obtain ⟨eq,ok⟩ := script_code read
  subst before
  obtain ⟨_,fresh,live,empty,eq⟩ := store written
  cases eq
  refine ⟨tree,ok,live,empty,fun run => (TemplateAudit.history run).scripts live,?_⟩
  intro token'
  let recd : ScriptRecord := ⟨r,tree,token'⟩
  let after : Heap := {h with
    scripts := fun i => if i = id then some recd else h.scripts i,
    importHistory := fun ref => if ref = .script id then {} else h.importHistory ref}
  have work : Runs δ h (do
      let t ← parseScriptCode r text opts
      Program.issue (.newScript ⟨r,t,token'⟩)) after (.ok id) :=
    Runs.bind_normal read (.step (.newScript fresh) .done)
  exact ⟨after,Runs.bind_normal work.capture .done,by simp [after,recd]⟩

/-- The same accepted syntax and compiled module are available with
every host handle, with the same record identity. -/
theorem parsed_module
    (parsed : Runs δ h (parseSourceModule r text token opts) mid (.ok (.ok m))) :
    ∃ tree code, SourceCode.Accepted .module (sourceFeatures r opts) text.pointsOf tree ∧
      ModuleBody.compile r tree opts = .ok code ∧
      mid.modules m = some (record r token tree code) ∧
      ∀ token', ∃ after, Runs δ h (parseSourceModule r text token' opts)
          after (.ok (.ok m)) ∧
        after.modules m = some {(record r token tree code) with hostDefined := token'} := by
  obtain ⟨tree,code,ok,compiled,fresh,live⟩ := source_module parsed
  exact ⟨_,_,ok,compiled,live,fun _ => SourceRejection.moduleStored ok compiled fresh⟩

theorem synthetic (value : Value) :
    Runs δ h (createDefaultExportSyntheticModule r value) f (.ok m) ↔
    h.modules m = none ∧ f = h.setModule m {realm := r,code := .defaultExport value,hostDefined := none} := by
  constructor
  · intro done
    obtain ⟨_,fresh,eq,same⟩ := store done
    cases same
    exact ⟨fresh,eq⟩
  · rintro ⟨fresh,rfl⟩
    exact .step (.newModule fresh) .done

theorem json {s : JSString} (done : Runs δ h (parseJSONModule r s) f (.ok m)) :
    ∃ before parsed, Runs δ h (JSON.parseJSON r s) before (.ok parsed) ∧
      before.modules m = none ∧
      f.modules m = some {realm := r,code := .defaultExport parsed.value,hostDefined := none,jsonSource := some s} := by
  unfold parseJSONModule at done
  obtain ⟨_,parsed,read,more⟩ := bind_ok done
  obtain ⟨_,id,created,more⟩ := bind_ok more
  obtain ⟨fresh,rfl⟩ := (synthetic _).mp created
  obtain ⟨_,x,load,tail⟩ := bind_ok more
  obtain ⟨_,live,rfl,eq⟩ := store load
  simp only [Heap.setModule,ite_true,Option.some.injEq] at live
  cases eq
  subst x
  obtain ⟨_,_,write,endRun⟩ := bind_ok tail
  cases endRun
  obtain ⟨_,rfl,_⟩ := store write
  exact ⟨_,parsed,read,fresh,by simp [Heap.setModule]⟩

end Ecma262.Runtime.HostLayer.Fields
