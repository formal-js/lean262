import Ecma262.Runtime.RegExpInstances
import Checks.RegExpStatic

namespace Checks.RegExpInstances

open Ecma262 Ecma262.Runtime Ecma262.Runtime.RegExpInstances Ecma262.Grammar

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2200

variable {r : Realm} {δ : Dispatch} {h h₁ h₂ : Heap} {o proto : ObjectId} {c : Cell}
  {err : Abrupt}

private theorem group (standard : r.browser = false) :
    Parsed r (lit "()") (lit "ig") (some (root RegExpStatic.parsed)) := by
  unfold Parsed
  rw [standard]
  exact RegExpStatic.parse_group

theorem new_group
    (standard : r.browser = false) (fresh : h.objects o = none)
    (found : h.objects r.regExpConstructor = some c)
    (builtin : c.flavor = .builtin .regExpCtor)
    (own : c.base.own (key "prototype") = some ⟨.data (.object proto) false,false,false⟩) :
    Runs (ecmaDispatch r) h
      (regExpConstructor r r.regExpConstructor (some r.regExpConstructor)
        (.string (lit "()")) (.string (lit "ig")))
      (afterInit (afterAlloc h o proto) o
        (install (allocated proto) r (lit "()") (lit "ig") (root RegExpStatic.parsed)) true)
      (.ok o) := by
  have getOwn : Executes (ecmaDispatch r) h (.invoke r.regExpConstructor (.own (key "prototype")))
      h (.ok (some ⟨.data (.object proto) false,false,false⟩)) := by
    rw [← own]
    refine .invoke found (body := .done (c.base.own (key "prototype"))) ?_ .done
    simp [ecmaDispatch,runtimeDispatch,builtin,builtinBody,ordinaryBody]
  have selected : Runs (ecmaDispatch r) h
      (getPrototypeFromConstructor r r.regExpConstructor Realm.regExpProto) h (.ok proto) := by
    refine .step (.invoke found (result := .ok (.object proto)) (h' := h)
      (body := ordinaryGet r.regExpConstructor (key "prototype") (.object r.regExpConstructor))
      ?_ ?_) .done
    simp [ecmaDispatch,runtimeDispatch,builtin,builtinBody,ordinaryBody]
    refine .step getOwn ?_
    exact .done
  exact create (ecma r {} {} none) selected fresh rfl (group standard)

def ready (r : Realm) (proto : ObjectId) : Cell :=
  reset (install (allocated proto) r (lit "()") (lit "ig") (root RegExpStatic.parsed))

theorem only_index (r : Realm) (proto : ObjectId) (k : Key) (ne : k ≠ Runtime.RegExpInstances.indexKey) :
    (ready r proto).base.own k = none := by
  simp [ready,reset,install,Cell.initializeSlots,allocated,Ordinary.put,ne,blank,
    ordinaryWithSlots,Ordinary.create]

def frozen (r : Realm) (proto : ObjectId) : Cell :=
  let c := ready r proto
  {c with base := c.base.put Runtime.RegExpInstances.indexKey (index (.number .zero) false)}

theorem can_freeze (r : Realm) (proto : ObjectId) :
    (ready r proto).base.defineOwnProperty Runtime.RegExpInstances.indexKey {fields := .data none (some false)} =
      (true,(frozen r proto).base) := by rfl

theorem nonwritable (standard : r.browser = false) (found : h.objects o = some (frozen r proto)) :
    let after := h.set o (install (frozen r proto) r (lit "()") (lit "m") (root RegExpStatic.parsed))
    Runs (ecmaDispatch r) h (regExpCompile r (.object o) (.string (lit "()")) (.string (lit "m")))
      after (.error (.fault .typeError)) ∧
    (after.objects o).bind Cell.regExp =
      some ⟨lit "()",lit "m",root RegExpStatic.parsed,false⟩ ∧
    (after.objects o).bind (fun c => c.base.own Runtime.RegExpInstances.indexKey) =
      some (index (.number .zero) false) := by
  have parsed : Parsed r (lit "()") (lit "m") (some (root RegExpStatic.parsed)) := by
    unfold Parsed
    rw [standard]
    exact RegExpStatic.parse_group
  refine ⟨compile_frozen (old := .number .zero) (ecma r {} {} none) found rfl rfl rfl rfl rfl parsed,?_⟩
  rw [Heap.get_set]
  constructor
  · change some (RegExp.Slots.mk _ _ _ r.browser) = _
    rw [standard]
  · rfl

theorem legacy_copy_rejects (found : h.objects o = some (ready r proto)) (flags : Value)
    (provided : flags ≠ .undefined) :
    Runs δ h (regExpCompile r (.object o) (.object o) flags) h (.error (.fault .typeError)) := by
  refine compile_iff.mpr (.inl ⟨h,o,.step (.read found) .done,.inr ⟨_,?_,rfl⟩⟩)
  exact legacy_rejects_flags found rfl provided

theorem recompile_bad_flags (found : h.objects o = some (ready r proto)) :
    Runs δ h (regExpCompile r (.object o) (.string (lit "()")) (.string (lit "ii")))
      h (.error (.fault .syntaxError)) := by
  refine compile_iff.mpr (.inl ⟨h,o,.step (.read found) .done,.inl
    ⟨h,(.string (lit "()"),.string (lit "ii")),.done,.inr ⟨_,?_,rfl⟩⟩⟩)
  exact invalid_flags (src := lit "()") (mods := lit "ii") .done .done rfl


theorem rejected_pair (src : JSString) :
    Runs δ h (regExpInitialize r o (.string src) (.string (lit "vu"))) h
      (.error (.fault .syntaxError)) :=
  invalid_pattern (src := src) (mods := lit "vu") .done .done rfl (incompatible _ _ _ rfl rfl)

theorem marker_brand (found : h.objects o = some (allocated proto)) :
    Runs δ h (requireRegExp (.object o)) h (.ok o) ∧
    Runs δ h (regExpArguments (.object o) .undefined true false) h (.ok (.undefined,.undefined)) ∧
    Runs δ h (regExpArguments (.object o) (.string (lit "g")) false true)
      h (.error (.fault .typeError)) :=
  ⟨.step (.read found) .done,allocated_arguments found _ _,legacy_rejects_flags found rfl (by decide)⟩

theorem override_match (found : h₁.objects o = some (ready r proto))
    (disabled : Executes δ h (.invoke o (.get (.sym r.matchSymbol) (.object o))) h₁
      (.ok (.boolean false))) :
    Runs δ h (isRegExp r (.object o)) h₁ (.ok false) ∧
    Runs δ h₁ (regExpArguments (.object o) .undefined false false) h₁
      (.ok (.string (lit "()"),.string (lit "ig"))) :=
  ⟨.step disabled .done,copy_original (slot := ⟨lit "()",lit "ig",_,_⟩) found rfl⟩

private def effect (h : Heap) {α} (cmd : Command α) (out : Outcome α) : Prop :=
  match cmd with
  | .read obj => ∃ cell, h.objects obj = some cell ∧ out = .ok cell
  | .resolve none => False
  | _ => True

private theorem law {cmd : Command α} {out : Outcome α}
    (run : Executes δ h cmd h₁ out) : effect h cmd out := by
  cases run <;> try exact trivial
  exact ⟨_,by assumption,rfl⟩

theorem uninitialized_flags (found : h.objects o = some (allocated proto))
    (u : Unit16) (v : Outcome Value) :
    ¬ Runs δ h (regExpHasFlag r (.object o) u) h₁ v := by
  intro run
  cases run with
  | step cmd next =>
    obtain ⟨_,cell,rfl⟩ := law cmd
    rw [found] at cell
    cases cell
    cases next with
    | step cmd _ => exact law cmd

theorem has_flag (found : h.objects o = some (ready r proto)) :
    Runs δ h (regExpHasFlag r (.object o) 103) h (.ok (.boolean true)) ∧
    Runs δ h (regExpHasFlag r (.object o) 117) h (.ok (.boolean false)) :=
  ⟨.step (.read found) (.step .resolve .done),.step (.read found) (.step .resolve .done)⟩

theorem prototype_accessors (found : h.objects r.regExpProto = some c)
    (plain : c.regExp = none) (slots : c.undefinedSlots = []) :
    Runs δ h (regExpSource r (.object r.regExpProto)) h (.ok (.string (lit "(?:)"))) ∧
    Runs δ h (regExpHasFlag r (.object r.regExpProto) 117) h (.ok .undefined) := by
  constructor <;> refine .step (.read found) ?_ <;>
    simp only [Program.bind,plain,slots,beq_self_eq_true] <;> exact .done

theorem source_throws_before_flags (obj flags fn : ObjectId)
    (getter : Executes δ h (.invoke obj (.get (.sym r.options.toPrimitiveSymbol) (.object obj)))
      h₁ (.ok (.object fn)))
    (found : h₁.objects fn = some c) (callable : c.callable = true)
    (thrown : Executes δ h₁ (.invoke fn (.call (.object obj) [.string (lit "string")]))
      h₂ (.error err)) :
    Runs δ h (regExpInitialize r o (.object obj) (.object flags)) h₂ (.error err) :=
  source_error (coercion_throws getter found callable thrown)

end Checks.RegExpInstances
