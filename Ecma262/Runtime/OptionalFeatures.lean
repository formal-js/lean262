module

public import Ecma262.Runtime.OptionalFeatures.Catalog
public import Ecma262.Runtime.OptionalFeatures.Initialization
public import Ecma262.Runtime.OptionalFeatures.Legacy
public import Ecma262.Runtime.OptionalFeatures.Methods

@[expose] public section

namespace Ecma262.Runtime.OptionalFeatures
open Conformance

variable {p : Profile} {wanted : Feature → Bool} {h before : Heap}
    {ext : Extensions} {δ : Dispatch} {api : Option LocaleAPI}

theorem Agrees.optional (same : Agrees p wanted) :
    OptionalProperties p h ↔ OptionalProperties (choose p wanted) h := by
  have proto : (p.realm.browser || p.proto) = (p.realm.browser || wanted .proto) := same .proto
  have acc : (p.realm.browser || p.accessors) = (p.realm.browser || wanted .accessors) :=
    same .accessors
  have weak : (p.realm.browser || p.hooks.weakRefConstructor) = (p.realm.browser || wanted .weak) :=
    same .weak
  constructor
  · intro ok
    refine ⟨ok.shared,?_,?_,?_⟩
    · simpa only [choose,proto] using! ok.proto
    · exact fun n a op mem => by simpa only [choose,acc] using! ok.methods n a op mem
    · simpa only [choose,weak] using! ok.weak
  · intro ok
    refine ⟨ok.shared,?_,?_,?_⟩
    · simpa only [choose,proto] using! ok.proto
    · exact fun n a op mem => by simpa only [choose,acc] using! ok.methods n a op mem
    · simpa only [choose,weak] using! ok.weak

theorem parser (p : Profile) (wanted : Feature → Bool) :
    SourceSupport p ext h ↔ SourceSupport (choose p wanted) ext h := by
  constructor <;> intro ok <;>
    exact ⟨ok.script,ok.module,ok.badScript,ok.badModule,ok.scriptErrorsOnly,ok.moduleErrorsOnly,
      ok.scriptSuccess,ok.moduleSuccess⟩

/-- Identical effective selections preserve the whole installation
contract, including any supported grammar extensions or locale API. -/
theorem Agrees.installation (same : Agrees p wanted) :
    Conformance.Installation p ext δ api before h ↔
      Conformance.Installation (choose p wanted) ext δ api before h := by
  have init : p.initializeFor api = (choose p wanted).initializeFor api := by
    cases api <;> simp only [Profile.initializeFor,same.initialize,show (choose p wanted).realm = p.realm from rfl]
  constructor
  · intro ok
    exact ⟨ok.grammar,ok.behavior,by rw [←init]; exact ok.initializedBy,
      same.optional.mp ok.optional,(parser p wanted).mp ok.parser⟩
  · intro ok
    exact ⟨ok.grammar,ok.behavior,by rw [init]; exact ok.initializedBy,
      same.optional.mpr ok.optional,(parser p wanted).mpr ok.parser⟩

/-- The host may add properties after installing the standard ones.
The corresponding reference initialization omits this extension and
must agree as well. No existence assumption on the extension is made. -/
theorem Agrees.obligations (same : Agrees p wanted) :
    Obligations p ext δ reader before standard t last reference api locale ↔
      Obligations (choose p wanted) ext δ reader before standard t last reference api locale := by
  let bare := fun q : Profile => {q with hooks := {q.hooks with addProperties := fun _ => pure ()}}
  have stripped : Agrees (bare p) wanted := by
    intro f
    have h := same f
    cases f <;> exact h
  have init : (bare p).initialize = (bare (choose p wanted)).initialize := stripped.initialize
  have standardSame : Runs p.dispatch before (bare p).initialize standard (.ok ()) ↔
      Runs (choose p wanted).dispatch before (bare (choose p wanted)).initialize standard (.ok ()) := by
    rw [init,(unchanged p wanted).1]
  constructor
  · intro ok
    have res := ok.restrictions
    exact ⟨ok.source,ok.dates,ok.start,standardSame.mp ok.standardRealm,same.installation.mp ok.installation,
      ok.additional,⟨res.syntaxRules,res.creation,res.property,res.locales,res.localeCalls⟩⟩
  · intro ok
    have res := ok.restrictions
    exact ⟨ok.source,ok.dates,ok.start,standardSame.mpr ok.standardRealm,same.installation.mpr ok.installation,
      ok.additional,⟨res.syntaxRules,res.creation,res.property,res.locales,res.localeCalls⟩⟩

theorem all_web (web : p.realm.browser = true)
    (post : StandardObjects.InitialState p.realm before core final thisValue (settings p)) :
    ∀ f, Offers p.realm before core final f :=
  fun f => catalog post f ((browser p web).1 f)

end Ecma262.Runtime.OptionalFeatures
