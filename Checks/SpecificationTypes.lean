import Ecma262.SpecificationTypes.Completion
import Ecma262.SpecificationTypes.Lists
import Ecma262.SpecificationTypes.Relations
import Ecma262.PropertyAttributes

namespace Checks.SpecificationTypes
open Ecma262 Ecma262.SpecificationTypes Ecma262.PropertyAttributes

theorem surrogate_before_bmp (cfg : RealmOptions) (order : Bool) :
    isLessThan cfg (.string ⟨[0xd800,0xdc00],by decide⟩) (.string ⟨[0xe000],by decide⟩) order =
      .done (some true) :=
  (less_than ..).mpr ⟨0,by simp,.inr ⟨0xd800,0xe000,rfl,rfl,by decide⟩⟩

theorem prefix_before_extension :
    Earlier [0x41,0xdfff] [0x41,0xdfff,0] :=
  (earlier_iff ..).mpr (by decide)

theorem generic_is_generic (e c : Option Bool) (old : Option Property) (ext : Bool) :
    Descriptor.validate ext ⟨.data none none,e,c⟩ old =
    Descriptor.validate ext ⟨.accessor none none,e,c⟩ old :=
  Record.equivalent_encodings _ _ _ _ rfl

theorem present_undefined_getter (p : ObjectId) :
    Record.validate false {getter := some none}
      (some ⟨.accessor (some p) none,true,false⟩) = none := by
  simp [Record.validate,Record.acceptable,Record.agrees]

theorem absent_getter (p : ObjectId) :
    Record.validate false {} (some ⟨.accessor (some p) none,true,false⟩) =
      some ⟨.accessor (some p) none,true,false⟩ := by
  simp [Record.validate,Record.acceptable,Record.agrees,Record.data,Record.assign]

theorem nan_frozen :
    Record.validate false {value := some (.number .nan)}
      (some ⟨.data (.number .nan) false,false,false⟩) =
      some ⟨.data (.number .nan) false,false,false⟩ := by decide

theorem zeros_distinct :
    Record.validate false {value := some (.number .negZero)}
      (some ⟨.data (.number .zero) false,false,false⟩) = none := by decide

theorem label_preserved (label : JSString) (x : Value) :
    (CompletionRecord.statement (.continueLoop none (some label))).update (some x) =
      CompletionRecord.statement (.continueLoop (some x) (some label)) := rfl

theorem any_payload (xs : List Value) :
    (CompletionRecord.normal none).update (some xs) = CompletionRecord.normal (some xs) := rfl

end Checks.SpecificationTypes
