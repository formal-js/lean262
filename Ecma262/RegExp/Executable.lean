module

public import Ecma262.RegExp.Executable.Total

@[expose] public section

namespace Ecma262.RegExp.Executable

def compiled (slots : Slots) :
    Option {fn : PatternMatcher (modeOf slots.flags) //
      compile slots.pattern slots.annexB slots.record = some fn} :=
  match found : Total.compile slots.pattern slots.annexB slots.record with
  | none => none
  | some fn => some ⟨fn,(Total.compile_eq ..).symm.trans found⟩

theorem compiled_eq (slots : Slots) :
    (compiled slots).map Subtype.val = compile slots.pattern slots.annexB slots.record := by
  conv => rhs; rw [← Total.compile_eq]
  unfold compiled
  split <;> symm <;> assumption

/-- The executable matcher preserves both layers of Option. An inner
none is a mismatch. The outer one records an undefined invocation. -/
abbrev run := Total.run
abbrev run_eq := Total.run_eq

end Ecma262.RegExp.Executable
