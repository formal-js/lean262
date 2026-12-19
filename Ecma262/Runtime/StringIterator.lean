module

public import Ecma262.Runtime.StringMethods

@[expose] public section

namespace Ecma262.Runtime

def stringStep (s : JSString) (index : Nat) : Option (Units × Nat) := do
  if h : index < s.val.length then
    let count := (UTF16.codePointAt s ⟨index,h⟩).count
    return ((s.val.drop index).take count,index + count)
  else none

theorem stringStep_end (s : JSString) (i : Nat) (h : s.val.length ≤ i) :
    stringStep s i = none := by simp [stringStep,Nat.not_lt.mpr h]

theorem stringStep_pair :
    stringStep ⟨[0xD801,0xDC01,0xD801],by decide⟩ 0 = some ([0xD801,0xDC01],2) := by decide

theorem stringStep_lone :
    stringStep ⟨[0xD801,0xDC01,0xD801],by decide⟩ 2 = some ([0xD801],3) := by decide

end Ecma262.Runtime
