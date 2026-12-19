import Ecma262.Runtime.EnvironmentRecords
import Ecma262.Runtime.FunctionExecution

namespace Checks.EnvironmentRecords
open Ecma262 Ecma262.Runtime Ecma262.Runtime.EnvironmentRecords

variable {δ : Dispatch} {h after : Heap} {i j : EnvId} {n : JSString}

/-- BindThisValue returns unused, initializes exactly once, and exposes
the new value to GetThisBinding without allowing reinitialization. -/
theorem bind_once {f : FunctionEnv} (found : h.envs i = some (.function f))
    (pending : f.thisBinding = .uninitialized) (v later : Value) (δ : Dispatch) :
    ∃ mid f', Runs δ h (bindThisValue i v) mid (.ok ()) ∧
      mid.envs i = some (.function f') ∧
      Runs δ mid (getThisBinding (.function f')) mid (.ok v) ∧
      Runs δ mid (bindThisValue i later) mid (.error (.fault .referenceError)) := by
  let fresh := {f with thisBinding := ThisBinding.initialized v}
  let mid := store h i (.function fresh)
  have entry : mid.envs i = some (.function fresh) := at_store
  exact ⟨mid,fresh,(bind_this_iff found).mpr (.inl ⟨pending,rfl,rfl⟩),entry,.done,
    (bind_this_iff entry).mpr (.inr ⟨⟨v,rfl⟩,rfl,rfl⟩)⟩

theorem lexical_skips_to_module {ctx : ExecutionContext} {m : ModuleEnv}
    (head : h.contexts.head? = some ctx) (start : ctx.lexical = some i)
    (arrow : h.envs i = some (.function (.create fn true j none)))
    (outer : h.envs j = some (.module m)) (δ : Dispatch) :
    Runs δ h resolveThisBinding h (.ok .undefined) := by
  apply resolve_this_iff.mpr
  exact ⟨j,.module m,⟨ctx,i,head,start,.skip arrow rfl rfl (.here outer rfl)⟩,.done⟩

/-- A lexical binding shadows its outer scopes before initialization.
Resolution succeeds and only the subsequent read raises ReferenceError. -/
theorem shadow_before_initialization {d : Declarative}
    (entry : h.envs i = some (.declarative d)) (outer : Chain h d.outer xs)
    (waiting : d.bindings n = some ⟨k,none⟩) (δ : Dispatch) (r : Realm) (strict : Bool) :
    Runs δ h (getIdentifierReference r (some i) n strict) h
      (.ok ⟨.binding i n,strict⟩) ∧
    Runs δ h (getBindingValue i n strict) h (.error (.fault .referenceError)) := by
  have chain := Chain.scope entry outer
  have search : firstBinding n ((i,.declarative d)::xs) = some (some i) := by
    simp [firstBinding,lexicalTest,Declarative.hasBinding,waiting]
  exact ⟨(first_binding_iff chain search).mpr ⟨rfl,rfl⟩,
    read_value_iff.mpr (.uninitialized entry rfl waiting)⟩

theorem missing_leaf (δ : Dispatch) (r : Realm) (h : Heap) (n : JSString) (strict : Bool) :
    Runs δ h (getIdentifierReference r none n strict) h (.ok ⟨.unresolved n,strict⟩) :=
  identifier_iff.mpr .exhausted

theorem throwing_unscopables {r : Realm} {o : ObjectEnv}
    (found : h.envs i = some (.object o)) (withEnv : o.isWith = true)
    (present : Runs δ h (hasProperty o.object (.str n)) mid (.ok true))
    (thrown : Runs δ mid (get o.object (.sym r.unscopablesSymbol)) after (.error err)) :
    Runs δ h (getIdentifierReference r (some i) n strict) after (.error err) :=
  identifier_iff.mpr (.abrupt found (object_search_iff.mpr (.listFailed present withEnv thrown)))

theorem duplicate_global {g : GlobalEnv} (found : h.envs i = some (.global g))
    (present : g.declarative.hasBinding n) (δ : Dispatch) (k : BindingKind) :
    Runs δ h (createBinding i n k) h (.error (.fault .typeError)) := by
  simp only [createBinding,bind,read_at found,hasLexicalDeclaration,present,ite_true]
  exact .done

theorem uninstantiated_module {m : ModuleEnv}
    (found : h.envs i = some (.module m)) (alias : m.imports n = some link)
    (empty : h.moduleEnv link.targetModule = none) (δ : Dispatch) (v : Value) :
    Runs δ h (getBindingValue i n true) h (.error (.fault .referenceError)) ∧
      Runs δ h (setMutableBinding i n v true) h (.error (.fault .typeError)) :=
  ⟨(import_waiting found alias empty).mpr ⟨rfl,rfl⟩,
   (import_immutable found alias).mpr ⟨rfl,rfl⟩⟩

theorem private_shadowing (first second third : Nat) (n : JSString) :
    PrivateEnv.resolve n (.scope (.scope .root [⟨first,n⟩]) [⟨second,n⟩,⟨third,n⟩]) =
      some ⟨second,n⟩ :=
  private_iff.mpr (.here (.head rfl))

theorem private_outer (x y : PrivateName) (different : y.description ≠ x.description) :
    PrivateEnv.resolve x.description (.scope (.scope .root [x]) [y]) = some x :=
  private_iff.mpr (.outer (by simpa using different) (.here (.head rfl)))

end Checks.EnvironmentRecords
