module

public import Ecma262.Runtime.StrictMode.Execution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.AnnexC

variable {r : Realm} {h : Heap} {o : ObjectId} {c : Cell} {k : Key}

private theorem ordinary {m : Method α} {p : Program α} (flavor : c.flavor = .ordinary)
    (plain : c.typedArray = none) (body : ordinaryBody o c m = some p) :
    (ecmaDispatch r).body h.contexts o c m = some p := by
  simp only [ecmaDispatch,runtimeDispatch,objectDispatch,flavor,plain]
  exact body

/-- A failed write follows from the concrete ordinary property descriptor,
without assuming that the internal method returns a particular status. -/
theorem read_only (value : Value) (found : h.objects o = some c) (flavor : c.flavor = .ordinary)
    (plain : c.typedArray = none) {p : Property} (own : c.base.own k = some p)
    (denied : (∃ v, p.fields = .data v false) ∨ (∃ getter, p.fields = .accessor getter none)) :
    Runs (ecmaDispatch r) h
      (putValue r (.ref ⟨.property (.object o) (.inl (keyValue k)) none,true⟩) value)
      h (.error (.fault .typeError)) := by
  apply set_failed
  refine .invoke found (body := ordinarySet o k value (.object o)) (ordinary flavor plain rfl) ?_
  refine .step (.invoke found (body := .done (some p)) (ordinary flavor plain ?_) .done) ?_
  · simp [ordinaryBody,own]
  · rcases p with ⟨fields,enum,conf⟩
    rcases denied with ⟨v,h⟩|⟨getter,h⟩ <;> cases h <;> exact .done

theorem nonconfigurable (found : h.objects o = some c) (flavor : c.flavor = .ordinary)
    (plain : c.typedArray = none) {p : Property} (own : c.base.own k = some p)
    (fixed : p.configurable = false) :
    Runs (ecmaDispatch r) h
      (deleteOperand r (.ref ⟨.property (.object o) (.inl (keyValue k)) none,true⟩))
      h (.error (.fault .typeError)) := by
  apply delete_failed
  refine .invoke found (body := saveChange o c (false,c.base)) (ordinary flavor plain ?_) .done
  simp [ordinaryBody,Ordinary.delete,own,fixed]

/-- For an ordinary receiver with null prototype this also discharges
the complete absent-property search. -/
theorem nonextensible (value : Value) (found : h.objects o = some c)
    (flavor : c.flavor = .ordinary) (plain : c.typedArray = none)
    (absent : c.base.own k = none) (proto : c.base.prototype = none)
    (closed : c.base.extensible = false) :
    Runs (ecmaDispatch r) h
      (putValue r (.ref ⟨.property (.object o) (.inl (keyValue k)) none,true⟩) value)
      h (.error (.fault .typeError)) := by
  apply set_failed
  have missing : Executes (ecmaDispatch r) h (.invoke o (.own k)) h (.ok none) := by
    refine .invoke found (body := .done none) (ordinary flavor plain ?_) .done
    simp [ordinaryBody,absent]
  refine .invoke found (body := ordinarySet o k value (.object o)) (ordinary flavor plain rfl) ?_
  refine .step missing (.step (.invoke found (body := .done none)
    (ordinary flavor plain ?_) .done) (.step missing ?_))
  · simp [ordinaryBody,proto]
  · refine .step (.invoke found (body := saveChange o c (false,c.base))
      (ordinary flavor plain ?_) .done) .done
    simp [ordinaryBody,Ordinary.defineOwnProperty,Descriptor.validate,absent,closed]

end Ecma262.Runtime.AnnexC
