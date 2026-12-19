module

public import Ecma262.Runtime.OptionalFeatures.Choice
public import Ecma262.Runtime.Conventions
public import Ecma262.Runtime.EnvironmentRecords.Effects

@[expose] public section

namespace Ecma262.Runtime.OptionalFeatures
open Conformance

variable {p : Profile} {h : Heap} {api : Option LocaleAPI} {δ : Dispatch}
    {name : JSString} {arity : Nat} {op : ObjectProtoMethod} {fn : ObjectId}

/-- The attribute is observable in the initial heap. An unavailable
object does not count as an absent property. -/
def Present (h : Heap) (obj : ObjectId) (name : JSString) :=
  ∃ prop, hasOwn h obj name (some prop)

theorem missing {obj : ObjectId} (absent : hasOwn h obj name none) : ¬Present h obj name := by
  rintro ⟨prop,c,atC,found⟩
  obtain ⟨d,atD,gone⟩ := absent
  cases atC.symm.trans atD
  cases found.symm.trans gone

theorem presence {obj : ObjectId} {flag : Bool} {prop : Property}
    (installed : hasOwn h obj name (if flag then some prop else none)) :
    Present h obj name ↔ flag = true := by
  cases flag
  · exact iff_of_false (missing installed) (by decide)
  · exact iff_of_true ⟨_,installed⟩ rfl

/-- A client can infer exactly which main-body property groups are
enabled. In particular, any one legacy method determines the whole
group and no switch for SharedArrayBuffer is inferred from a browser. -/
theorem observable (ok : OptionalProperties p h) :
    (Present h p.realm.objectProto (lit "__proto__") ↔ enabled p .proto = true) ∧
    (∀ n a m, (n,a,m) ∈ legacyMethods →
      (Present h p.realm.objectProto n ↔ enabled p .accessors = true)) ∧
    (Present h (p.realm.weakProto .ref) (lit "constructor") ↔ enabled p .weak = true) ∧
    (Present h p.realm.globalObject (lit "SharedArrayBuffer") ↔ p.hooks.sharedAccess.exposed = true) := by
  refine ⟨?_,?_,presence ok.weak,presence ok.shared⟩
  · have attr := ok.proto
    change (if enabled p .proto then _ else _) at attr
    cases flag : enabled p .proto <;> simp only [flag,ite_true,Bool.false_eq_true,ite_false] at attr
    · exact iff_of_false (missing attr) (by decide)
    · obtain ⟨_,_,pair,_⟩ := attr
      exact iff_of_true ⟨_,pair⟩ rfl
  · intro n a m member
    have attr := ok.methods n a m member
    change (if enabled p .accessors then _ else _) at attr
    cases flag : enabled p .accessors <;> simp only [flag,ite_true,Bool.false_eq_true,ite_false] at attr
    · exact iff_of_false (missing attr) (by decide)
    · obtain ⟨_,prop,_⟩ := attr
      exact iff_of_true ⟨_,prop⟩ rfl

/-- All finite effects of a call, including arbitrary receivers,
arguments, and abrupt outcomes. -/
def Invokes (δ : Dispatch) (r : Realm) (h : Heap) (fn : ObjectId) (op : ObjectProtoMethod) :=
  ∀ recv args final out, Runs δ h (call (.object fn) recv args) final out ↔
    Runs δ h (withContext {realm := r,function := some fn}
      (exposeThrow r (objectProtoMethod r op recv args))) final out

theorem invoke_iff (sem : preservesSemantics p δ api)
    (live : installedFunction p.realm h fn (.objectProto op) name arity) :
    Invokes δ p.realm h fn op := by
  obtain ⟨c,found,code,realm,callable,_⟩ := live
  intro recv args final out
  rw [sem,sem]
  let body := withContext {realm := p.realm,function := some fn}
    (exposeThrow p.realm (objectProtoMethod p.realm op recv args))
  have active : (p.dispatchFor api).body h.contexts fn c (.call recv args) = some body := by
    cases api <;> simp only [Profile.dispatchFor,Profile.dispatch,ecmaDispatch,code,
      runtimeDispatch,localeEntry?,builtinBody,realm] <;> rfl
  have entry : Runs (p.dispatchFor api) h (call (.object fn) recv args) final out ↔
      Runs (p.dispatchFor api) h (invoke fn (.call recv args)) final out := by
    constructor
    · intro run
      cases run with
      | step cmd next =>
        obtain ⟨_,atC,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
        cases found.symm.trans atC
        simp only [bind,Program.bind,callable,ite_true] at next
        exact next
    · intro run
      refine .step (.read found) ?_
      simp only [bind,Program.bind,callable,ite_true]
      exact run
  rw [entry,Conventions.method_iff]
  constructor
  · rintro ⟨d,program,atD,impl,run⟩
    cases found.symm.trans atD
    cases active.symm.trans impl
    exact run
  · exact fun run => ⟨c,body,found,active,run⟩

def MethodAt (δ : Dispatch) (r : Realm) (h : Heap) (n : JSString) (arity : Nat)
    (op : ObjectProtoMethod) :=
  ∃ fn, hasOwn h r.objectProto n (some ⟨.data (.object fn) true,false,true⟩) ∧
    installedFunction r h fn (.objectProto op) n arity ∧ Invokes δ r h fn op

def Both (δ : Dispatch) (r : Realm) (h : Heap) :=
  ∃ g s, hasOwn h r.objectProto (lit "__proto__")
    (some ⟨.accessor (some g) (some s),false,true⟩) ∧
    installedFunction r h g (.objectProto .getProto) (lit "get __proto__") 0 ∧
    installedFunction r h s (.objectProto .setProto) (lit "set __proto__") 1 ∧
    Invokes δ r h g .getProto ∧ Invokes δ r h s .setProto

theorem pair (sem : preservesSemantics p δ api) (ok : OptionalProperties p h) :
    Present h p.realm.objectProto (lit "__proto__") ↔ Both δ p.realm h := by
  constructor
  · intro seen
    have selected := (observable ok).1.mp seen
    have attr := ok.proto
    simp only [enabled,request] at selected
    rw [ite_eq_left selected] at attr
    obtain ⟨g,s,prop,get,set⟩ := attr
    exact ⟨g,s,prop,get,set,invoke_iff sem get,invoke_iff sem set⟩
  · rintro ⟨_,_,prop,_⟩
    exact ⟨_,prop⟩

/-- Observing any member forces all four actual built-ins with
their prescribed metadata and semantics, even under an extension. -/
theorem collective (sem : preservesSemantics p δ api) (ok : OptionalProperties p h)
    (member : (name,arity,op) ∈ legacyMethods) :
    Present h p.realm.objectProto name ↔
      ∀ n a m, (n,a,m) ∈ legacyMethods → MethodAt δ p.realm h n a m := by
  constructor
  · intro seen n a m mem
    have selected := ((observable ok).2.1 _ _ _ member).mp seen
    have attr := ok.methods n a m mem
    simp only [enabled,request] at selected
    rw [ite_eq_left selected] at attr
    obtain ⟨fn,prop,live⟩ := attr
    exact ⟨fn,prop,live,invoke_iff sem live⟩
  · intro group
    obtain ⟨_,prop,_⟩ := group _ _ _ member
    exact ⟨_,prop⟩

end Ecma262.Runtime.OptionalFeatures
