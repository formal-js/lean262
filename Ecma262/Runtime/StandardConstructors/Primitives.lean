module

public import Ecma262.Runtime.StandardConstructors.Inheritance

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

open Instances

variable {n : Number} {s : JSString} {args : List Value}

/-- After arbitrary user conversion code, resolve NewTarget.prototype
against the resulting heap. Freshness is needed only after that lookup. -/
theorem Installed.number (live : Installed r h .number)
    (conversion : Runs (ecmaDispatch caller opts host policy) (inside h r .number)
      (numberInput r args) mid (.ok n))
    (parent : Runs (ecmaDispatch caller opts host policy) mid
      (getPrototypeFromConstructor r nt Realm.numberProto) final (.ok proto))
    (fresh : final.objects o = none) :
    let ready := final.set o (ordinaryWithSlots (some proto) ["NumberData"])
    let result := restore h (ready.set o (wrapper proto (.number n)))
    Runs (ecmaDispatch caller opts host policy) h (construct r.numberConstructor args (some nt))
      result (.ok o) ∧
      result.objects o = some (wrapper proto (.number n)) ∧
      Runs (ecmaDispatch caller opts host policy) result (thisNumberValue (.object o)) result (.ok n) := by
  intro ready result
  refine ⟨live.new args (Runs.bind_normal conversion (boxed_with_prototype (.number n) parent fresh)),
    Heap.get_set ..,?_⟩
  exact .step (.read (Heap.get_set ..)) .done

theorem Installed.string (live : Installed r h .string)
    (conversion : Runs (ecmaDispatch caller opts host policy) (inside h r .string)
      (stringInput r false args) mid (.ok s))
    (parent : Runs (ecmaDispatch caller opts host policy) mid
      (getPrototypeFromConstructor r nt Realm.stringProto) final (.ok proto))
    (fresh : final.objects o = none) :
    let cell := StringInstances.initial s (some proto)
    let result := restore h (final.set o cell)
    Runs (ecmaDispatch caller opts host policy) h (construct r.stringConstructor args (some nt))
      result (.ok o) ∧
      result.objects o = some cell ∧ StringInstances.Shape s cell ∧ cell.base.prototype = some proto ∧
      Runs (ecmaDispatch caller opts host policy) result (thisStringValue (.object o)) result (.ok s) := by
  intro cell result
  have found : result.objects o = some cell := Heap.get_set ..
  exact ⟨live.new args (Runs.bind_normal conversion (Runs.bind_normal parent
    (StringInstances.create _ s _ fresh))),found,StringInstances.shape_initial ..,rfl,
    StringInstances.unbox _ found (StringInstances.shape_initial ..)⟩

theorem Installed.date (live : Installed r h .date)
    (conversion : Runs (ecmaDispatch caller opts host policy) (inside h r .date)
      (dateInput r args) mid (.ok n))
    (parent : Runs (ecmaDispatch caller opts host policy) mid
      (getPrototypeFromConstructor r nt Realm.dateProto) final (.ok proto))
    (fresh : final.objects o = none) :
    let ready := final.set o (ordinaryWithSlots (some proto) ["DateValue"])
    let result := restore h (ready.set o (dateCell proto n))
    Runs (ecmaDispatch caller opts host policy) h (construct r.dateConstructor args (some nt))
      result (.ok o) ∧ result.objects o = some (dateCell proto n) ∧
      Runs (ecmaDispatch caller opts host policy) result (DateFn.requireDate (.object o))
        result (.ok (o,n)) := by
  intro ready result
  have found : result.objects o = some (dateCell proto n) := Heap.get_set ..
  exact ⟨live.new args (date_instance r nt args conversion parent fresh).1,
    found,.step (.read found) .done⟩

/-- A zero-argument Date call reads the host clock just as a call with
arbitrarily many arguments does. ToDateString is applied to that UTC
time value using the selected realm's time zone and name policy. -/
theorem Installed.date_call (live : Installed r h .date)
    (clock : Executes (ecmaDispatch caller opts host policy) (inside h r .date)
      .now mid (.ok time))
    (formatted : Runs (ecmaDispatch caller opts host policy) mid
      (LocalDateFn.toDateString r (Number.ofInt time.val)) final (.ok s))
    (recv : Value) (values : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object r.dateConstructor) recv values)
      (restore h final) (.ok (.string s)) := by
  apply live.called
  have now : Runs (ecmaDispatch caller opts host policy) (inside h r .date) dateNow mid
      (.ok (Number.ofInt time.val)) := .step clock .done
  exact Runs.bind_normal now (Runs.bind_normal formatted .done)

theorem date_arity (r : Realm) (v w : Value) (vs : List Value) :
    dateInput r [] = dateNow ∧
    dateInput r [v] = (do return Date.timeClip (← singleDateValue r v)) ∧
    dateInput r (v::w::vs) = (do
      let wall ← DateFn.fromArguments r (v::w::vs)
      return Date.timeClip (← LocalDateFn.convertUTC r.timeZone wall)) := ⟨rfl,rfl,rfl⟩

theorem copy_date {c : Cell} (found : h.objects o = some c) (slot : c.dateValue = some n) :
    Runs δ h (dateInput r [.object o]) h (.ok (Date.timeClip n)) := by
  refine .step (.read found) ?_
  simp only [Program.bind,slot]
  exact .done

/-- Primitive conversions that differ from ordinary ToNumber, ToBigInt
or ToString. String(Symbol()) is allowed only for a direct call. -/
theorem exceptions (r : Realm) (sym : SymbolId) (z : Int) (n : Number) (extra : List Value) :
    convert r [] .number = .done (.number .zero) ∧
    convert r (.bigint z :: extra) .number = .done (.number (.ofInt z)) ∧
    convert r (.number n :: extra) .bigint = (do
      return .bigint (← interpret (numberToBigInt n))) ∧
    convert r [] .string = .done (.string JSString.empty) ∧
    convert r (.symbol sym :: extra) .string =
      (do return .string (← symbolDescriptiveString sym)) ∧
    create r nt (.symbol sym :: extra) .string = .raise .typeError :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Installed.number_default (live : Installed r h .number) (fresh : h.objects o = none) :
    let ready := h.set o (ordinaryWithSlots (some r.numberProto) ["NumberData"])
    Runs (ecmaDispatch caller opts host policy) h (construct r.numberConstructor)
      (ready.set o (wrapper r.numberProto (.number .zero))) (.ok o) :=
  (live.number (n := .zero) (args := []) .done (live.pushed.lookup Realm.numberProto) fresh).1

theorem Installed.string_default (live : Installed r h .string) (fresh : h.objects o = none) :
    Runs (ecmaDispatch caller opts host policy) h (construct r.stringConstructor)
      (h.set o (StringInstances.initial JSString.empty (some r.stringProto))) (.ok o) :=
  (live.string (s := JSString.empty) (args := []) .done (live.pushed.lookup Realm.stringProto) fresh).1

end Ecma262.Runtime.StandardConstructors
