import Ecma262.Runtime.OptionalFeatures
import Ecma262.Runtime.Installation.Profiles
import Checks.RealmAudit

namespace Checks.OptionalFeatures
open Ecma262 Ecma262.Runtime Ecma262.Runtime.RealmLayout Ecma262.Runtime.RealmStages
open Ecma262.Runtime.OptionalFeatures Ecma262.Runtime.Conformance
open Ecma262.Runtime.Installation (profile optional)
open Checks.RealmLayout (empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Even a browser configured to request none of the optional properties
exposes all of them. The method calls here are on the final heap, after
the default global bindings have been created. -/
theorem web (p : Policies) (browser : p.browser = true) (dda : p.web.enabled = true) :
    let r := realm p
    let cfg := profile r (fun _ => dda)
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      (∀ wanted, Runs cfg.dispatch empty (choose cfg wanted).initialize b.heap (.ok ())) ∧
      (∀ f, Offers r empty a.heap b.heap f) ∧
      Both cfg.dispatch r b.heap ∧
      ∀ n len op, (n,len,op) ∈ legacyMethods → MethodAt cfg.dispatch r b.heap n len op := by
  intro r cfg
  obtain ⟨a,b,run,post,_,owned,_,_,test⟩ := Checks.RealmAudit.installation p
  have ok : OptionalProperties cfg b.heap := optional _ owned test
  have sem : preservesSemantics cfg cfg.dispatch none := fun _ _ _ _ _ => Iff.rfl
  have on : ∀ f, enabled cfg f = true := (Ecma262.Runtime.OptionalFeatures.browser cfg browser).1
  refine ⟨a,b,run,?_,all_web (p := cfg) browser post,(pair sem ok).mp ?_,
    (collective (name := lit "__defineGetter__") (arity := 2) (op := .defineGetter)
      sem ok (.head _)).mp ?_⟩
  · intro wanted
    rw [←browser_initializer cfg browser]
    exact run.run
  · exact (observable ok).1.mpr (on .proto)
  · exact ((observable ok).2.1 _ _ _ (.head _)).mpr (on .accessors)

/-- The default non-browser keeps WeakRef's constructor link and does
not create either optional property family on Object.prototype. -/
theorem defaults (p : Policies) (outside : p.browser = false) :
    let r := realm p
    ∃ a b : State, Bootstrapped r empty {} .concurrent a b ∧
      Offers r empty a.heap b.heap .weak ∧
      hasOwn b.heap (r.weakProto .ref) (lit "constructor")
        (some ⟨.data (.object (r.weakConstructor .ref)) true,false,true⟩) ∧
      ¬Present b.heap r.objectProto (lit "__proto__") ∧
      ∀ n len op, (n,len,op) ∈ legacyMethods → ¬Present b.heap r.objectProto n := by
  intro r
  obtain ⟨a,b,run,post,_,owned,_,_,test⟩ := Checks.RealmAudit.installation p
  have notWeb : r.browser = false := outside
  let cfg := profile r (fun web => by rw [notWeb] at web; contradiction)
  have ok : OptionalProperties cfg b.heap := optional _ owned test
  have weak : enabled cfg .weak = true := Bool.or_true _
  refine ⟨a,b,run,catalog (p := cfg) post .weak weak,?_,?_,?_⟩
  · have property := ok.weak
    change hasOwn b.heap _ _ (if enabled cfg .weak then _ else _) at property
    rw [ite_eq_left weak] at property
    exact property
  · intro seen
    have disabled : enabled cfg .proto = false := (Bool.or_false _).trans notWeb
    exact Bool.noConfusion (disabled.symm.trans ((observable ok).1.mp seen))
  · intro n len op mem seen
    have disabled : enabled cfg .accessors = false := (Bool.or_false _).trans notWeb
    exact Bool.noConfusion (disabled.symm.trans (((observable ok).2.1 _ _ _ mem).mp seen))

theorem selective (p : Profile) (outside : p.realm.browser = false) :
    let cfg := choose p (fun f => decide (f ∈ [.string .bold,.getYear,.unescape,.accessors]))
    enabled cfg (.string .bold) = true ∧ enabled cfg (.string .big) = false ∧
    enabled cfg .getYear = true ∧ enabled cfg .setYear = false ∧
    enabled cfg .unescape = true ∧ enabled cfg .escape = false ∧
    enabled cfg .accessors = true ∧ enabled cfg .proto = false ∧
    enabled cfg .weak = false ∧ cfg.features = p.features := by
  dsimp only
  rw [independent p outside]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Checks.OptionalFeatures
