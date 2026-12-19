import Ecma262.Runtime.ModuleResolution

namespace Checks.ModuleResolution
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ModuleResolution

def rootId : ModuleId := ⟨0⟩
def left : ModuleId := ⟨1⟩
def right : ModuleId := ⟨2⟩
def leaf : ModuleId := ⟨3⟩

def x : JSString := ⟨[120],by decide⟩
def y : JSString := ⟨[121],by decide⟩
def z : JSString := ⟨[122],by decide⟩
def a : ModuleRequest := ⟨⟨[97],by decide⟩,[]⟩
def b : ModuleRequest := ⟨⟨[98],by decide⟩,[]⟩
def c : ModuleRequest := ⟨⟨[99],by decide⟩,[]⟩
def both : List LoadedModuleRequest := [⟨a,left⟩,⟨b,right⟩]
def twoStars : ExportPartition := {starEntries := [.star a,.star b]}

theorem no_match : getImportedModule both c = none := by rfl

theorem ambiguous_load_is_assertion :
    getImportedModule [⟨a,left⟩,⟨a,right⟩] a = none := by rfl

theorem attribute_order_ignored :
    let r : ModuleRequest := ⟨z,[⟨x,y⟩,⟨y,x⟩]⟩
    getImportedModule [⟨r,left⟩] ⟨z,[⟨y,x⟩,⟨x,y⟩]⟩ = some left := by rfl

theorem synthetic_ignores_visits (m : ModuleId) (names : List JSString) (g : ModuleGraph)
    (known : g m = some (.synthetic names)) (seen : ExportStarSet) :
    GetExportedNames g m seen seen names := by
  apply GetExportedNames.finish
  simp [namesAction,known]

theorem synthetic_repeated (m : ModuleId) (names : List JSString) (g : ModuleGraph)
    (known : g m = some (.synthetic names)) (seen : ResolveSet) (s : JSString)
    (exported : s ∈ names) :
    ResolveExport g m s seen seen (.binding ⟨m,.named s⟩) := by
  apply ResolveExport.finish
  simp [resolveAction,known,exported]

def conflictGraph : ModuleGraph := fun m => match m.id with
  | 0 => some (.source twoStars both)
  | 1 => some (.synthetic [moduleDefault,x,y])
  | 2 => some (.synthetic [x,z])
  | _ => none

theorem exports_include_conflicts : ExportedNames conflictGraph rootId [x,y,z] := by
  refine ⟨[rootId],.stars rfl ?_⟩
  exact .next rfl (.finish rfl) (.next rfl (.finish rfl) .done)

theorem ambiguous_x : Resolves conflictGraph rootId x .ambiguous := by
  refine ⟨[(rootId,x)],.stars rfl ?_⟩
  exact .next rfl (.finish rfl) rfl (.conflict rfl (.finish rfl) rfl)

theorem y_survives_missing : Resolves conflictGraph rootId y (.binding ⟨left,.named y⟩) := by
  refine ⟨[(rootId,y)],.stars rfl ?_⟩
  exact .next rfl (.finish rfl) rfl (.next rfl (.finish rfl) rfl .done)

theorem default_not_propagated : Resolves conflictGraph rootId moduleDefault .missing :=
  ⟨[(rootId,moduleDefault)],.finish rfl⟩

def circular : ModuleGraph := fun m => match m.id with
  | 0 => some (.source {localEntries := [.localBinding y y],starEntries := [.star a]} [⟨a,left⟩])
  | 1 => some (.source {localEntries := [.localBinding z z],starEntries := [.star b]} [⟨b,rootId⟩])
  | _ => none

theorem circular_names : GetExportedNames circular rootId [] [rootId,left] [y,z] := by
  exact .stars rfl (.next rfl (.stars rfl (.next rfl (.finish rfl) .done)) .done)

theorem circular_miss : ResolveExport circular rootId x [] [(rootId,x),(left,x)] .missing := by
  exact .stars rfl (.next rfl (.stars rfl (.next rfl (.finish rfl) rfl .done)) rfl .done)

def diamond : ModuleGraph := fun m => match m.id with
  | 0 => some (.source twoStars both)
  | 1 | 2 => some (.source {indirectEntries := [.indirect c (.named y) x]} [⟨c,leaf⟩])
  | 3 => some (.source {localEntries := [.localBinding z y]} [])
  | _ => none

theorem diamond_shared_visits :
    ResolveExport diamond rootId x [] [(rootId,x),(left,x),(leaf,y),(right,x)]
      (.binding ⟨leaf,.named z⟩) := by
  exact .stars rfl (.next rfl (.follow rfl (.finish rfl)) rfl
    (.next rfl (.follow rfl (.finish rfl)) rfl .done))

def namespaceGraph : ModuleGraph := fun m => match m.id with
  | 0 => some (.source twoStars both)
  | 1 | 2 => some (.source {indirectEntries := [.indirect c .namespaceObject x]} [⟨c,leaf⟩])
  | 3 => some (.synthetic [])
  | _ => none

theorem namespace_same_binding :
    Resolves namespaceGraph rootId x (.binding ⟨leaf,.namespaceObject⟩) := by
  refine ⟨[(rootId,x),(left,x),(right,x)],.stars rfl ?_⟩
  exact .next rfl (.finish rfl) rfl (.next rfl (.finish rfl) rfl .done)

theorem different_names_conflict :
    combine (some ⟨leaf,.named x⟩) (.binding ⟨leaf,.named y⟩) = .conflict := by rfl

theorem conflict_cannot_bind (binding : ResolvedBinding) :
    ¬ Resolves conflictGraph rootId x (.binding binding) := by
  intro found
  cases ambiguous_x.unique found

def shadowing : ModuleGraph := fun m => match m.id with
  | 0 => some (.source {
      localEntries := [.localBinding y x]
      indirectEntries := [.indirect a (.named x) moduleDefault]
      starEntries := [.star a,.star b]} both)
  | 1 => some (.synthetic [x])
  | 2 => some (.synthetic [x])
  | _ => none

theorem explicit_local_beats_stars :
    ResolveExport shadowing rootId x [] [(rootId,x)] (.binding ⟨rootId,.named y⟩) :=
  .finish rfl

theorem explicit_default_can_reexport :
    ResolveExport shadowing rootId moduleDefault [] [(rootId,moduleDefault)]
      (.binding ⟨left,.named x⟩) := .follow rfl (.finish rfl)

theorem unloaded_has_no_result {g : ModuleGraph} {m : ModuleId} (absent : g m = none)
    (name : JSString) (result : Resolution) : ¬ Resolves g m name result := by
  rintro ⟨_,run⟩
  cases run <;> simp [resolveAction,absent] at *

theorem child_conflict_stops {g : ModuleGraph} {m : ModuleId} {loaded : List LoadedModuleRequest}
    {request : ModuleRequest} (found : getImportedModule loaded request = some m)
    (ambiguous : ResolveExport g m name start visited .ambiguous)
    (rest : List ModuleRequest) (prior : Option ResolvedBinding) :
    ResolveStars g loaded name (request :: rest) start prior visited .ambiguous :=
  .conflict found ambiguous rfl

end Checks.ModuleResolution
