import Ecma262.Runtime.Conventions
import Checks.TimeZone
import Ecma262.Runtime.DateParse
import Ecma262.Runtime.EnvironmentRecords.Effects

namespace Checks.DateDomain
open Ecma262 Ecma262.Runtime Ecma262.Runtime.LocalDateFn Ecma262.TimeZone

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192

theorem write_iff (δ : Dispatch) (h final : Heap) (sys : TimeZone.System) (obj : ObjectId)
    (wall : Number) (out : Outcome Value) :
    Runs δ h (storeLocal sys obj wall) final out ↔
      ∃ v, utc? sys wall = some v ∧ Runs δ h (DateFn.store obj v) final out := by
  unfold storeLocal convertUTC
  cases eq : utc? sys wall with
  | some n =>
    constructor
    · exact fun run => ⟨n,rfl,run⟩
    · rintro ⟨_,eq,run⟩; cases eq; exact run
  | none =>
    constructor
    · intro run
      rcases Conventions.question_iff.mp run with ⟨_,_,fail,_⟩ | ⟨_,fail,_⟩ <;>
        exact False.elim (EnvironmentRecords.no_required fail)
    · rintro ⟨_,bad,_⟩; contradiction

theorem before_earliest (δ : Dispatch) (h final : Heap) (obj : ObjectId) (out : Outcome Value) :
    ¬ Runs δ h (storeLocal utcOnly obj (.ofInt (-8640000000000001))) final out := by
  rw [write_iff,Checks.TimeZone.no_predecessor.1]
  rintro ⟨_,bad,_⟩
  contradiction

theorem explicit_nan (obj : ObjectId) :
    storeLocal utcOnly obj .nan = DateFn.store obj .nan := by
  unfold storeLocal convertUTC
  rw [Checks.TimeZone.no_predecessor.2]
  rfl

theorem first_valid_candidate (obj : ObjectId) :
    let z := transitionRules (minEpochNanoseconds + 1800000000000) 7200000000000 0
    let t := Number.ofInt (-8639999996400000)
    storeLocal (Checks.TimeZone.system z) obj t = DateFn.store obj t := by
  dsimp only
  unfold storeLocal convertUTC
  rw [Checks.TimeZone.bounded_first]
  rfl

theorem unrecognizable (r : Realm) :
    DateParse.parse {r with timeZone := utcOnly, dateFallback := fun _ => some ⟨0,by decide⟩}
      (lit "-271821-04-19T23:59:59.999") = .nan := by
  have test : DateParse.readISO ((lit "-271821-04-19T23:59:59.999").val.map Fin.val) =
      some {year := -271821,month := 4,day := 19,hour := 23,minute := 59,second := 59,ms := 999,offset := none} := by decide +kernel
  simp only [DateParse.parse,test]
  decide +kernel

end Checks.DateDomain
