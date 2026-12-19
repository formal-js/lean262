module

public import Ecma262.Runtime.SymbolAudit.Calls
public import Ecma262.Runtime.TemplateAudit.Untagged
public import Ecma262.CollectionKeys.Methods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open WeakConstructors (enter)
open CollectionKeys.Methods

set_option maxRecDepth 8192
set_option maxHeartbeats 1950000

/-- Precisely the two accepted cases of ThisSymbolValue. Object
acceptance depends on an internal slot, not a prototype or property. -/
inductive Receiver (h : Heap) : Value → SymbolId → Prop
  | primitive : Receiver h (.symbol s) s
  | boxed {o : ObjectId} {c : Cell} (found : h.objects o = some c)
      (slot : c.primitive = some (.symbol s)) : Receiver h (.object o) s

variable {r caller : Realm} {h f : Heap} {fn o : ObjectId} {op : Op}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv v : Value} {s : SymbolId} {δ : Dispatch}

theorem Receiver.entered (valid : Receiver h recv s) :
    Receiver (enter h r fn) recv s := by
  cases valid with
  | primitive => exact .primitive
  | boxed live slot => exact .boxed live slot

theorem Receiver.then_iff (valid : Receiver h recv s) {next : SymbolId → Program α} :
    Runs δ h ((thisSymbolValue recv).bind next) f out ↔ Runs δ h (next s) f out := by
  cases valid with
  | primitive => rfl
  | boxed live slot =>
    simp only [thisSymbolValue,Bind.bind,Program.bind_assoc,read_at live,slot]
    rfl

theorem Receiver.raw (valid : Receiver h recv s) :
    Runs δ h (thisSymbolValue recv) h (.ok s) := by
  cases valid with
  | primitive => exact .done
  | boxed live slot =>
    refine .step (.read live) ?_
    simp only [Program.bind,slot]
    exact .done

theorem At.value (entry : At r h op fn) (which : op = .valueOf ∨ op = .primitive)
    (valid : Receiver h recv s) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) recv args) h (.ok (.symbol s)) := by
  apply entry.normal
  rcases which with rfl|rfl <;> exact Runs.bind_normal valid.entered.raw .done

theorem At.description (entry : At r h .description fn)
    (valid : Receiver h recv s) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) h
      (.ok (((h.symbolDescriptions s).map Value.string).getD .undefined)) := by
  apply entry.normal
  exact Runs.bind_normal valid.entered.raw (.step .description .done)

/-- All four prototype operations reject the same receivers, before
examining their arguments. The error object belongs to the method owner. -/
theorem At.incompatible (entry : At r h op fn) (prototype : op ∈
      [Op.primitive,.valueOf,.string,.description])
    (existsObject : ∀ x, recv = .object x → ∃ c, h.objects x = some c)
    (invalid : ∀ s, ¬Receiver h recv s) (free : h.objects o = none) (args : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  have bad : Runs (ecmaDispatch caller opts host policy) (enter h r fn) (thisSymbolValue recv)
      (enter h r fn) (.error (.fault .typeError)) := by
    cases recv <;> try exact .done
    · exact (invalid _ .primitive).elim
    · obtain ⟨c,found⟩ := existsObject _ rfl
      refine .step (.read found) ?_
      cases slot : c.primitive with
      | none => simp only [Program.bind,slot]; exact .done
      | some box =>
        cases box <;> simp only [Program.bind,slot] <;>
          first | exact .done | exact (invalid _ (.boxed found slot)).elim
  apply entry.typeError _ free
  simp only [List.mem_cons,List.not_mem_nil,or_false] at prototype
  rcases prototype with rfl|rfl|rfl|rfl <;> apply Runs.bind_abrupt bad

def units (d : Option JSString) : Units :=
  literalUnits "Symbol(" ++ (d.getD JSString.empty).val ++ [41]

theorem units_length (d : Option JSString) :
    (units d).length = (d.getD JSString.empty).val.length + 8 := by
  simp only [units,List.length_append,List.length_cons,List.length_nil]
  rw [show (literalUnits "Symbol(").length = 7 from rfl]
  omega

private def observed (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .description s, out => f = h ∧ out = .ok (h.symbolDescriptions s)
  | _, _, _ => True

private theorem observe {op : Command α} {out : Outcome α}
    (ran : Executes δ h op f out) : observed h f op out := by
  cases ran <;> first | exact True.intro | exact ⟨rfl,rfl⟩

theorem Receiver.string (valid : Receiver h recv s) :
    Runs δ h (symbolToString recv) f out ↔
      f = h ∧ ∃ text : JSString, text.val = units (h.symbolDescriptions s) ∧
        out = .ok (.string text) := by
  unfold symbolToString
  simp only [Bind.bind,valid.then_iff,symbolDescriptiveString,Program.bind_assoc]
  constructor
  · intro run
    cases run with
    | step issue rest =>
      obtain ⟨eq,rfl⟩ := observe issue
      rw [eq] at rest
      change Runs _ _ (Program.bind (buildString (units (h.symbolDescriptions s))) _) _ _ at rest
      rw [Conventions.question_iff] at rest
      rcases rest with ⟨_,_,built,endRun⟩|⟨_,built,_⟩
      · cases endRun
        change ReferenceRecords.run _ _ _ _ _ at built
        rw [TemplateAudit.joined] at built
        obtain ⟨rfl,text,eq,id⟩ := built
        cases id
        exact ⟨rfl,_,eq,rfl⟩
      · change ReferenceRecords.run _ _ _ _ _ at built
        rw [TemplateAudit.joined] at built
        obtain ⟨_,_,_,bad⟩ := built
        contradiction
  · rintro ⟨rfl,⟨us,ok⟩,eq,rfl⟩
    change us = _ at eq
    subst us
    exact .step .description (.step (.string ok) .done)

/-- The observable domain includes lone surrogates. The only bound is
the actual String maximum, including the eight delimiting code units. -/
theorem At.string (entry : At r h .string fn) (valid : Receiver h recv s) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
      f = h ∧ ∃ text : JSString, text.val = units (h.symbolDescriptions s) ∧
        out = .ok (.string text) := by
  cases out with
  | ok v =>
    rw [entry.ok]
    constructor
    · rintro ⟨_,run,rfl⟩
      obtain ⟨rfl,res⟩ := valid.entered.string.mp run
      exact ⟨rfl,res⟩
    · rintro ⟨rfl,res⟩
      exact ⟨_,valid.entered.string.mpr ⟨rfl,res⟩,rfl⟩
  | error e =>
    rw [entry.abrupt]
    constructor
    · rintro ⟨_,_,_,run,_⟩
      obtain ⟨_,_,_,bad⟩ := valid.entered.string.mp run
      contradiction
    · rintro ⟨_,_,_,bad⟩
      contradiction

theorem At.string_domain (entry : At r h .string fn) (valid : Receiver h recv s) :
    (∃ f out, Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out) ↔
      ((h.symbolDescriptions s).getD JSString.empty).val.length + 8 < 2^53 := by
  rw [←units_length]
  constructor
  · rintro ⟨_,_,run⟩
    obtain ⟨_,text,eq,_⟩ := (entry.string valid).mp run
    rw [←eq]
    exact text.property
  · intro validLen
    let text : JSString := ⟨_,validLen⟩
    exact ⟨h,.ok (.string text),(entry.string valid).mpr ⟨rfl,text,rfl,rfl⟩⟩

end Ecma262.Runtime.SymbolAudit
