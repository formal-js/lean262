module

public import Ecma262.RegExp.Executable.Total

@[expose] public section

namespace Ecma262.RegExp.PatternSyntaxAudit.Unicode
open Grammar

variable {m : Mode}

theorem range (mode : m ≠ .bmp) (s t : CharSet m) : characterRangeOrUnion s t = characterRange s t := by
  apply CharSet.ext
  intro xs
  simp [characterRangeOrUnion,CharSet.union,CharSet.restrict,mode]

theorem interval (mode : m ≠ .bmp) (a b : Bool) : compileRange m a = compileRange m b := by
  funext lo hi s t
  have flag : (m == .bmp) = false := beq_eq_false_iff_ne.mpr mode
  simp only [compileRange,flag,Bool.and_false,range mode,ite_self]

theorem sets (mode : m ≠ .bmp) (a b : Bool) (property : PropertyCompiler)
    (ic : Bool) (node : Node) :
    compileToCharSetWith property m ic node a = compileToCharSetWith property m ic node b := by
  simp only [compileToCharSetWith,interval mode a b]

theorem classes (mode : m ≠ .bmp) (a b : Bool) (property : PropertyCompiler)
    (ic : Bool) (node : Node) :
    compileCharacterClassWith property m ic node a = compileCharacterClassWith property m ic node b := by
  simp only [compileCharacterClassWith,sets mode a b]

theorem resolve (mode : m ≠ .bmp) (a b : Bool) :
    Compilation.resolve (m := m) a = Compilation.resolve b := by
  funext req record dir
  cases req <;> simp only [Compilation.resolve,compileCharacterClass,compileToCharSet,
    classes mode a b,sets mode a b]

theorem compile_eq (mode : m ≠ .bmp) (a b : Bool) (tree : Node) (record : Record m) :
    compile tree a record = compile tree b record := by
  have emit : Compilation.emit (m := m) tree a = Compilation.emit tree b := by
    funext node children
    rw [Compilation.emit,resolve mode a b]
    rfl
  rw [compile,compile,compileSubpattern,compileSubpattern,emit]

/-- Equality covers all inputs, offsets, captures, and both kinds of
failure. Neither the early-error test nor the grammar is needed here,
because the compiler's only Annex B switch is the class range rule. -/
theorem match_eq (flags source : JSString) (mode : modeOf flags ≠ .bmp) (a b : Bool)
    (tree : Node) (input : JSString) (start : Nat) :
    matchAt ⟨source,flags,tree,a⟩ input start = matchAt ⟨source,flags,tree,b⟩ input start := by
  unfold matchAt
  dsimp only
  rw [compile_eq mode a b]
  rfl

theorem executable (flags source : JSString) (mode : modeOf flags ≠ .bmp) (a b : Bool)
    (tree : Node) (input : JSString) (start : Nat) :
    Executable.Total.matchAt ⟨source,flags,tree,a⟩ input start =
      Executable.Total.matchAt ⟨source,flags,tree,b⟩ input start := by
  rw [Executable.Total.matchAt_eq,Executable.Total.matchAt_eq,match_eq _ _ mode a b]

end Ecma262.RegExp.PatternSyntaxAudit.Unicode
