module

public import Ecma262.Grammar.ModuleNames

@[expose] public section

namespace Ecma262.Runtime
open Grammar

/-- The graph projects modules after LoadRequestedModules succeeds. A
missing record or failed assertion has no derivation, distinct from a
well-formed resolution that returns null. -/
inductive ModuleView where
  | source (exports : ExportPartition) (loaded : List LoadedModuleRequest)
  | synthetic (names : List JSString)

abbrev ModuleGraph := ModuleId → Option ModuleView

def getImportedModule (loaded : List LoadedModuleRequest) (request : ModuleRequest) :
    Option ModuleId := do
  let [record] := loaded.filter (fun r => moduleRequestsEqual r.toModuleRequest request) | none
  return record.target

structure ResolvedBinding where
  target : ModuleId
  bindingName : ImportName
  deriving DecidableEq

inductive Resolution where
  | missing
  | ambiguous
  | binding (value : ResolvedBinding)
  deriving DecidableEq

abbrev ExportStarSet := List ModuleId
abbrev ResolveSet := List (ModuleId × JSString)

namespace ModuleResolution

/-- Check the slot invariants rather than silently dropping misplaced
entries when interpreting an externally supplied module graph. -/
structure SourceEntries where
  locals : List (JSString × JSString)
  indirect : List (ModuleRequest × ImportName × JSString)
  stars : List ModuleRequest

def sourceEntries (p : ExportPartition) : Option SourceEntries := do
  let locals ← p.localEntries.mapM fun
    | .localBinding binding name => some (binding,name)
    | _ => none
  let indirect ← p.indirectEntries.mapM fun
    | .indirect req imported name => some (req,imported,name)
    | _ => none
  let stars ← p.starEntries.mapM fun
    | .star req => some req
    | _ => none
  return ⟨locals,indirect,stars⟩

def addStarNames (names additional : List JSString) : List JSString :=
  additional.foldl (fun found name =>
    if name == moduleDefault || found.contains name then found else found ++ [name]) names

inductive NamesAction where
  | finish (names : List JSString)
  | stars (loaded : List LoadedModuleRequest) (requests : List ModuleRequest) (names : List JSString)

def namesAction (g : ModuleGraph) (m : ModuleId) (seen : ExportStarSet) :
    Option (ExportStarSet × NamesAction) := do
  match ← g m with
  | .synthetic names => return (seen,.finish names)
  | .source exports loaded =>
    if seen.contains m then return (seen,.finish [])
    let entries ← sourceEntries exports
    let names := entries.locals.map Prod.snd ++ entries.indirect.map (·.2.2)
    return (seen ++ [m],.stars loaded entries.stars names)

inductive ResolveAction where
  | finish (result : Resolution)
  | follow (m : ModuleId) (name : JSString)
  | stars (loaded : List LoadedModuleRequest) (requests : List ModuleRequest)

def resolveAction (g : ModuleGraph) (m : ModuleId) (name : JSString) (seen : ResolveSet) :
    Option (ResolveSet × ResolveAction) := do
  match ← g m with
  | .synthetic names =>
    if names.contains name then return (seen,.finish (.binding ⟨m,.named name⟩))
    return (seen,.finish .missing)
  | .source exports loaded =>
    if seen.contains (m,name) then return (seen,.finish .missing)
    let visited := seen ++ [(m,name)]
    let entries ← sourceEntries exports
    if let some (binding,_) := entries.locals.find? (fun e => e.2 == name) then
      return (visited,.finish (.binding ⟨m,.named binding⟩))
    if let some (request,imported,_) := entries.indirect.find? (fun e => e.2.2 == name) then
      let target ← getImportedModule loaded request
      match imported with
      | .namespaceObject => return (visited,.finish (.binding ⟨target,.namespaceObject⟩))
      | .named original => return (visited,.follow target original)
    if name == moduleDefault then return (visited,.finish .missing)
    return (visited,.stars loaded entries.stars)

inductive StarAction where
  | conflict
  | collect (candidate : Option ResolvedBinding)

def combine (prior : Option ResolvedBinding) : Resolution → StarAction
  | .missing => .collect prior
  | .ambiguous => .conflict
  | .binding b =>
    match prior with
    | none => .collect (some b)
    | some a => if a = b then .collect prior else .conflict

def finish : Option ResolvedBinding → Resolution
  | none => .missing
  | some b => .binding b

end ModuleResolution
open ModuleResolution

/- Inputs and outputs for the same mutable exportStarSet are threaded
through recursive calls, including calls on successive star entries. -/
mutual
inductive GetExportedNames (g : ModuleGraph) :
    ModuleId → ExportStarSet → ExportStarSet → List JSString → Prop where
  | finish (step : namesAction g m start = some (final,.finish names)) :
      GetExportedNames g m start final names
  | stars (step : namesAction g m start = some (visited,.stars loaded requests initial))
      (run : GetStarNames g loaded requests visited initial final names) :
      GetExportedNames g m start final names

inductive GetStarNames (g : ModuleGraph) :
    List LoadedModuleRequest → List ModuleRequest → ExportStarSet → List JSString →
    ExportStarSet → List JSString → Prop where
  | done : GetStarNames g loaded [] seen names seen names
  | next (found : getImportedModule loaded request = some m)
      (visit : GetExportedNames g m start visited additions)
      (rest : GetStarNames g loaded requests visited (addStarNames initial additions) final names) :
      GetStarNames g loaded (request :: requests) start initial final names
end

/- Null and ambiguous are separate results. In particular, an ambiguous
star stops the search immediately, even when more entries remain. -/
mutual
inductive ResolveExport (g : ModuleGraph) :
    ModuleId → JSString → ResolveSet → ResolveSet → Resolution → Prop where
  | finish (step : resolveAction g m name start = some (final,.finish result)) :
      ResolveExport g m name start final result
  | follow (step : resolveAction g m name start = some (visited,.follow target original))
      (visit : ResolveExport g target original visited final result) :
      ResolveExport g m name start final result
  | stars (step : resolveAction g m name start = some (visited,.stars loaded requests))
      (run : ResolveStars g loaded name requests visited none final result) :
      ResolveExport g m name start final result

inductive ResolveStars (g : ModuleGraph) :
    List LoadedModuleRequest → JSString → List ModuleRequest → ResolveSet →
    Option ResolvedBinding → ResolveSet → Resolution → Prop where
  | done : ResolveStars g loaded name [] seen candidate seen (finish candidate)
  | conflict (found : getImportedModule loaded request = some m)
      (visit : ResolveExport g m name start visited child)
      (different : combine prior child = .conflict) :
      ResolveStars g loaded name (request :: requests) start prior visited .ambiguous
  | next (found : getImportedModule loaded request = some m)
      (visit : ResolveExport g m name start visited child)
      (compatible : combine prior child = .collect candidate)
      (rest : ResolveStars g loaded name requests visited candidate final result) :
      ResolveStars g loaded name (request :: requests) start prior final result
end

def ExportedNames (g : ModuleGraph) (m : ModuleId) (names : List JSString) : Prop :=
  ∃ visited, GetExportedNames g m [] visited names

def Resolves (g : ModuleGraph) (m : ModuleId) (name : JSString) (result : Resolution) : Prop :=
  ∃ visited, ResolveExport g m name [] visited result

variable {g : ModuleGraph} {m : ModuleId} {name : JSString}

theorem GetExportedNames.deterministic (run : GetExportedNames g m start final names) :
    ∀ after result, GetExportedNames g m start after result → final = after ∧ names = result := by
  induction run using GetExportedNames.rec
    (motive_2 := fun loaded requests start initial final names _ =>
      ∀ after result, GetStarNames g loaded requests start initial after result →
        final = after ∧ names = result) with
  | finish step => intro _ _ other; cases other <;> grind
  | stars step _ ih => intro _ _ other; cases other <;> grind
  | done _ _ other => cases other; exact ⟨rfl,rfl⟩
  | next found _ _ visit rest _ _ other => cases other <;> grind

theorem ResolveExport.deterministic (run : ResolveExport g m name start final value) :
    ∀ after result, ResolveExport g m name start after result → final = after ∧ value = result := by
  induction run using ResolveExport.rec
    (motive_2 := fun loaded n requests start prior final value _ =>
      ∀ after result, ResolveStars g loaded n requests start prior after result →
        final = after ∧ value = result) with
  | finish step => intro _ _ other; cases other <;> grind
  | follow step _ ih => intro _ _ other; cases other <;> grind
  | stars step _ ih => intro _ _ other; cases other <;> grind
  | done _ _ other => cases other; exact ⟨rfl,rfl⟩
  | conflict found _ different ih _ _ other => cases other <;> grind
  | next found _ compatible _ visit rest _ _ other => cases other <;> grind

theorem ExportedNames.unique (first : ExportedNames g m a) (second : ExportedNames g m b) :
    a = b := by
  obtain ⟨_,x⟩ := first
  obtain ⟨_,y⟩ := second
  exact (x.deterministic _ _ y).2

theorem Resolves.unique (first : Resolves g m name a) (second : Resolves g m name b) :
    a = b := by
  obtain ⟨_,x⟩ := first
  obtain ⟨_,y⟩ := second
  exact (x.deterministic _ _ y).2

end Ecma262.Runtime
