module

public import Ecma262.Runtime.ModuleResolution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner
open Grammar ModuleResolution

/- The fuel bounds derivation height, including the spine of each list of
star exports. Every result carries the outgoing visit set as well as its
proof. A missing graph entry, a broken slot invariant or exhaustion stops
the search, without manufacturing a JavaScript resolution. -/
mutual
def resolveFrom (g : ModuleGraph) (m : ModuleId) (name : JSString) (seen : ResolveSet) :
    Nat → Option {p : ResolveSet × Resolution // ResolveExport g m name seen p.1 p.2}
  | 0 => none
  | fuel + 1 => do
    match step : resolveAction g m name seen with
    | none => none
    | some (visited,.finish result) => return ⟨(visited,result),.finish step⟩
    | some (visited,.follow target original) =>
      let ⟨p,visit⟩ ← resolveFrom g target original visited fuel
      return ⟨p,.follow step visit⟩
    | some (visited,.stars loaded requests) =>
      let ⟨p,run⟩ ← resolveStars g loaded name requests visited none fuel
      return ⟨p,.stars step run⟩

def resolveStars (g : ModuleGraph) (loaded : List LoadedModuleRequest) (name : JSString)
    (requests : List ModuleRequest) (seen : ResolveSet) (prior : Option ResolvedBinding) :
    Nat → Option {p : ResolveSet × Resolution // ResolveStars g loaded name requests seen prior p.1 p.2}
  | 0 => none
  | fuel + 1 =>
    match requests with
    | [] => some ⟨(seen,finish prior),.done⟩
    | request :: rest =>
      match found : getImportedModule loaded request with
      | none => none
      | some m => do
        let ⟨p,visit⟩ ← resolveFrom g m name seen fuel
        match merged : combine prior p.2 with
        | .conflict => return ⟨(p.1,.ambiguous),.conflict found visit merged⟩
        | .collect candidate =>
          let ⟨q,tail⟩ ← resolveStars g loaded name rest p.1 candidate fuel
          return ⟨q,.next found visit merged tail⟩
end

mutual
def exportedFrom (g : ModuleGraph) (m : ModuleId) (seen : ExportStarSet) :
    Nat → Option {p : ExportStarSet × List JSString // GetExportedNames g m seen p.1 p.2}
  | 0 => none
  | fuel + 1 => do
    match step : namesAction g m seen with
    | none => none
    | some (visited,.finish names) => return ⟨(visited,names),.finish step⟩
    | some (visited,.stars loaded requests names) =>
      let ⟨p,run⟩ ← exportedStars g loaded requests visited names fuel
      return ⟨p,.stars step run⟩

def exportedStars (g : ModuleGraph) (loaded : List LoadedModuleRequest)
    (requests : List ModuleRequest) (seen : ExportStarSet) (names : List JSString) :
    Nat → Option {p : ExportStarSet × List JSString // GetStarNames g loaded requests seen names p.1 p.2}
  | 0 => none
  | fuel + 1 =>
    match requests with
    | [] => some ⟨(seen,names),.done⟩
    | request :: rest =>
      match found : getImportedModule loaded request with
      | none => none
      | some m => do
        let ⟨p,visit⟩ ← exportedFrom g m seen fuel
        let ⟨q,tail⟩ ← exportedStars g loaded rest p.1 (addStarNames names p.2) fuel
        return ⟨q,.next found visit tail⟩
end

/-- ResolveExport begins with an empty resolveSet. A successful result
may be missing, ambiguous or an actual binding. -/
def resolve (g : ModuleGraph) (m : ModuleId) (name : JSString) (fuel : Nat) :
    Option {r : Resolution // Resolves g m name r} := do
  let ⟨p,run⟩ ← resolveFrom g m name [] fuel
  return ⟨p.2,p.1,run⟩

/-- GetExportedNames includes ambiguous names. Filtering those names
belongs to GetModuleNamespace, after this search has returned. -/
def exported (g : ModuleGraph) (m : ModuleId) (fuel : Nat) :
    Option {ns : List JSString // ExportedNames g m ns} := do
  let ⟨p,run⟩ ← exportedFrom g m [] fuel
  return ⟨p.2,p.1,run⟩

/-- The chosen fuel is only a search bound. Each derivation is found
at every sufficiently large bound, with exactly its result. -/
def EventuallyReturns (search : Nat → Option α) (answer : α) : Prop :=
  ∃ k, ∀ fuel, k ≤ fuel → search fuel = some answer

private theorem eventualStep {search : Nat → Option α} {answer : α} {k : Nat}
    (ok : ∀ n, k ≤ n → search (n + 1) = some answer) : EventuallyReturns search answer := by
  refine ⟨k + 1, ?_⟩
  rintro (_|n) h
  · omega
  exact ok n (by omega)

theorem exportedFrom_complete {g m seen final ns} (run : GetExportedNames g m seen final ns) :
    EventuallyReturns (exportedFrom g m seen) ⟨(final,ns),run⟩ := by
  induction run using GetExportedNames.rec
    (motive_2 := fun loaded requests seen names final ns run =>
      EventuallyReturns (exportedStars g loaded requests seen names) ⟨(final,ns),run⟩) with
  | finish action =>
    apply eventualStep (k := 0)
    intro n _
    rw [exportedFrom]
    split <;> rename_i eq <;> rw [action] at eq <;> cases eq
    rfl
  | stars action _ ih =>
    obtain ⟨k,ok⟩ := ih
    apply eventualStep (k := k)
    intro n hn
    rw [exportedFrom]
    split <;> rename_i eq <;> rw [action] at eq <;> cases eq
    rw [ok n hn]
    rfl
  | done => apply eventualStep (k := 0); intros; rfl
  | next found _ _ visit rest =>
    obtain ⟨a,va⟩ := visit
    obtain ⟨b,vb⟩ := rest
    apply eventualStep (k := max a b)
    intro n h
    rw [exportedStars]
    simp only
    split <;> rename_i eq <;> rw [found] at eq <;> cases eq
    rw [va n (by omega)]
    simp only [Option.bind_eq_bind,Option.bind_some,vb n (by omega)]
    rfl

theorem resolveFrom_complete {g m name seen final result}
    (run : ResolveExport g m name seen final result) :
    EventuallyReturns (resolveFrom g m name seen) ⟨(final,result),run⟩ := by
  induction run using ResolveExport.rec
    (motive_2 := fun loaded name requests seen prior final result run =>
      EventuallyReturns (resolveStars g loaded name requests seen prior) ⟨(final,result),run⟩) with
  | finish action =>
    apply eventualStep (k := 0)
    intro n _
    rw [resolveFrom]
    split <;> rename_i eq <;> rw [action] at eq <;> cases eq
    rfl
  | follow action _ ih | stars action _ ih =>
    obtain ⟨k,ok⟩ := ih
    apply eventualStep (k := k)
    intro n hn
    rw [resolveFrom]
    split <;> rename_i eq <;> rw [action] at eq <;> cases eq
    rw [ok n hn]
    rfl
  | done => apply eventualStep (k := 0); intros; rfl
  | conflict found _ diff visit =>
    obtain ⟨k,ok⟩ := visit
    apply eventualStep (k := k)
    intro n hn
    rw [resolveStars]
    simp only
    split <;> rename_i eq <;> rw [found] at eq <;> cases eq
    rw [ok n hn]
    simp only [Option.bind_eq_bind,Option.bind_some]
    split <;> rename_i eq <;> rw [diff] at eq <;> cases eq
    rfl
  | next found _ merged _ visit rest =>
    obtain ⟨a,va⟩ := visit
    obtain ⟨b,vb⟩ := rest
    apply eventualStep (k := max a b)
    intro n h
    rw [resolveStars]
    simp only
    split <;> rename_i eq <;> rw [found] at eq <;> cases eq
    rw [va n (by omega)]
    simp only [Option.bind_eq_bind,Option.bind_some]
    split <;> rename_i eq <;> rw [merged] at eq <;> cases eq
    rw [vb n (by omega)]
    rfl

theorem resolve_complete {g m name result} (run : Resolves g m name result) :
    EventuallyReturns (resolve g m name) ⟨result,run⟩ := by
  obtain ⟨_,derivation⟩ := run
  obtain ⟨k,ok⟩ := resolveFrom_complete derivation
  refine ⟨k,fun n hn => ?_⟩
  rw [resolve,ok n hn]
  rfl

theorem exported_complete {g m ns} (run : ExportedNames g m ns) :
    EventuallyReturns (exported g m) ⟨ns,run⟩ := by
  obtain ⟨_,derivation⟩ := run
  obtain ⟨k,ok⟩ := exportedFrom_complete derivation
  refine ⟨k,fun n hn => ?_⟩
  rw [exported,ok n hn]
  rfl

end Ecma262.Runtime.Runner
