module

public import Ecma262.Runtime.Dynamic
public import Ecma262.Runtime.HostLayer.Permission

@[expose] public section

namespace Ecma262.Runtime.HostLayer.Source
open Grammar
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {h f : Heap} {o : ObjectId} {c : Cell} {result : Outcome Value}
  {s : JSString} {name : Option JSString}

def save (h : Heap) (o : ObjectId) (s : JSString) : Heap :=
  {h with nativeTexts := fun i => if i = o then some s else h.nativeTexts i}

def Native (h : Heap) (o : ObjectId) (name : Option JSString) (f : Heap) (s : JSString) :=
  NativeRepresentation name s ∧ (∀ prior, h.nativeTexts o = some prior → prior = s) ∧
    f = save h o s

def Fact (δ : Dispatch) (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .nativeText fn initial, out => ∃ text, out = .ok text ∧ Native h fn initial f text
  | _, .string units, out => ∃ text, out = .ok text ∧ text.val = units ∧ f = h
  | _, .sourceAvailable fn, out => f = h ∧ out = .ok (δ.host.sourceAvailable fn)
  | _, .supportedAttributes, out => f = h ∧ out = .ok δ.host.importAttributes.supported
  | _, .codeForEval obj, out => f = h ∧ out = .ok (δ.host.codeForEval h obj)
  | _, _, _ => True

theorem fact {cmd : Command α} {out : Outcome α} (step : Executes δ h cmd f out) :
    Fact δ h f cmd out := by
  cases step <;> try exact True.intro
  case nativeText => exact ⟨_,rfl,by assumption,by assumption,rfl⟩
  case string => exact ⟨_,rfl,rfl,rfl⟩
  all_goals exact ⟨rfl,rfl⟩

theorem available {out : Outcome Bool} :
    Runs δ h (Program.issue (.sourceAvailable o)) f out ↔
      f = h ∧ out = .ok (δ.host.sourceAvailable o) := by
  rw [issue_iff]
  exact ⟨fact,by rintro ⟨rfl,rfl⟩; exact .sourceAvailable⟩

theorem attributes {out : Outcome (List JSString)} :
    Runs δ h (Program.issue .supportedAttributes) f out ↔
      f = h ∧ out = .ok δ.host.importAttributes.supported := by
  rw [issue_iff]
  exact ⟨fact,by rintro ⟨rfl,rfl⟩; exact .supportedAttributes⟩

theorem eval {out : Outcome (Option JSString)} :
    Runs δ h (codeForEval (.object o)) f out ↔
      f = h ∧ out = .ok (δ.host.codeForEval h o) := by
  change Runs δ h (Program.issue (.codeForEval o)) f out ↔ _
  rw [issue_iff]
  exact ⟨fact,by rintro ⟨rfl,rfl⟩; exact .codeForEval⟩

theorem native_iff {out : Outcome JSString} :
    Runs δ h (Program.issue (.nativeText o name)) f out ↔
      ∃ text, out = .ok text ∧ Native h o name f text := by
  rw [issue_iff]
  exact ⟨fact,by rintro ⟨_,rfl,valid,stable,rfl⟩; exact .nativeText valid stable⟩

def source (c : Cell) : Option Grammar.Source :=
  match c.flavor with
  | .function fn => some fn.sourceText
  | .builtin .defaultClassConstructor => c.builtinSourceText
  | _ => none

def initial (c : Cell) : Option JSString :=
  match c.flavor with
  | .builtin .. | .revoker .. => c.initialName
  | _ => none


def fallback (o : ObjectId) (c : Cell) : Program Value := do
  unless c.callable do return ← .raise .typeError
  return .string (← Program.issue (.nativeText o (initial c)))

def selectText (o : ObjectId) (c : Cell) (src : Option Grammar.Source) : Program Value := do
  if let some text := src then
    if ← Program.issue (.sourceAvailable o) then
      return .string (← buildString (text.flatMap UTF16.encode))
  fallback o c

theorem read_iff (live : h.objects o = some c) :
    Runs δ h (functionToString (.object o)) f result ↔
      Runs δ h (selectText o c (source c)) f result := by
  constructor
  · intro run
    cases run with
    | step cmd tail =>
      obtain ⟨_,seen,rfl,rfl⟩ := EnvironmentRecords.evidence cmd
      cases Option.some.inj (seen.symm.trans live)
      exact tail
  · exact fun run => .step (.read live) run

def Fallback (h : Heap) (o : ObjectId) (c : Cell) (f : Heap) (out : Outcome Value) :=
  if c.callable then ∃ text, Native h o (initial c) f text ∧ out = .ok (.string text)
  else f = h ∧ out = .error (.fault .typeError)

theorem fallback_iff : Runs δ h (fallback o c) f result ↔ Fallback h o c f result := by
  unfold fallback Fallback
  cases ok : c.callable <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done
  · constructor
    · intro run
      cases run with
      | step cmd tail =>
        obtain ⟨text,rfl,valid⟩ := fact cmd
        cases tail
        exact ⟨text,valid,rfl⟩
    · rintro ⟨text,⟨valid,stable,rfl⟩,rfl⟩
      exact .step (.nativeText valid stable) .done

def Printed (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell) (f : Heap)
    (out : Outcome Value) :=
  match source c with
  | none => Fallback h o c f out
  | some src =>
    if δ.host.sourceAvailable o then
      ∃ s : JSString, s.val = src.flatMap UTF16.encode ∧ f = h ∧ out = (Except.ok (Value.string s) : Outcome Value)
    else Fallback h o c f out

theorem print_iff (live : h.objects o = some c) :
    Runs δ h (functionToString (.object o)) f result ↔ Printed δ h o c f result := by
  rw [read_iff live]
  unfold Printed
  cases source c with
  | none => exact fallback_iff
  | some src =>
    constructor
    · intro run
      cases run with
      | step cmd tail =>
        obtain ⟨rfl,rfl⟩ := fact cmd
        cases visible : δ.host.sourceAvailable o <;> simp only [visible,Program.bind,Bool.false_eq_true,ite_false,ite_true] at tail ⊢
        · exact fallback_iff.mp tail
        · cases tail with
          | step build last =>
            obtain ⟨s,rfl,units,rfl⟩ := fact build
            cases last
            exact ⟨s,units,rfl,rfl⟩
    · intro print
      refine .step .sourceAvailable ?_
      cases visible : δ.host.sourceAvailable o <;> simp only [visible,Program.bind,Bool.false_eq_true,ite_false,ite_true] at print ⊢
      · exact fallback_iff.mpr print
      · obtain ⟨⟨us,bound⟩,eq,rfl,rfl⟩ := print
        change us = _ at eq
        subst us
        exact .step (.string bound) .done


theorem repeat_fallback {last : Heap} {second : Outcome Value}
    (one : Fallback h o c f result) (two : Fallback f o c last second) :
    second = result ∧ last = f := by
  unfold Fallback at one two
  split at one
  next callable =>
    rw [ite_eq_left callable] at two
    obtain ⟨s,⟨_,_,rfl⟩,rfl⟩ := one
    obtain ⟨s',⟨_,stable,rfl⟩,rfl⟩ := two
    cases stable s (by simp [save])
    exact ⟨rfl,by simp [save]; funext i; by_cases eq : i = o <;> simp [eq]⟩
  next no =>
    rw [ite_eq_right no] at two
    exact ⟨two.2.trans one.2.symm,two.1⟩

theorem same_display {last : Heap} {second : Outcome Value}
    (live : h.objects o = some c)
    (one : Runs δ h (functionToString (.object o)) f result)
    (two : Runs δ f (functionToString (.object o)) last second) :
    second = result ∧ last = f := by
  have first := (print_iff live).mp one
  have still : f.objects o = some c := by
    have fallback_live (ok : Fallback h o c f result) : f.objects o = some c := by
      unfold Fallback at ok
      split at ok
      · obtain ⟨_,⟨_,_,rfl⟩,_⟩ := ok; exact live
      · rw [ok.1]; exact live
    unfold Printed at first
    split at first
    · exact fallback_live first
    · split at first
      · obtain ⟨_,_,rfl,_⟩ := first; exact live
      · exact fallback_live first
  have next := (print_iff still).mp two
  unfold Printed at first next
  cases eq : source c <;> rw [eq] at first next
  · exact repeat_fallback first next
  · cases access : δ.host.sourceAvailable o <;>
      simp only [access,Bool.false_eq_true,ite_true,ite_false] at first next
    · exact repeat_fallback first next
    · obtain ⟨s,units,rfl,rfl⟩ := first
      obtain ⟨t,other,rfl,rfl⟩ := next
      cases Subtype.ext (other.trans units.symm)
      exact ⟨rfl,rfl⟩

theorem primitive (v : Value) (nonObject : ∀ id, v ≠ .object id) :
    Runs δ h (functionToString v) f result ↔ f = h ∧ result = .error (.fault .typeError) := by
  cases v
  case object id => exact False.elim (nonObject id rfl)
  all_goals
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact .done

end Ecma262.Runtime.HostLayer.Source
