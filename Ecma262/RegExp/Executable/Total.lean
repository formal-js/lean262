module

public import Ecma262.RegExp.Input
public import Ecma262.RegExp.Executable.Classes
-- The splitter of `compileCharacterClassWith` realized there refers to
-- auxiliary definitions that its module keeps private.
import all Ecma262.RegExp.Executable.Classes
public import Ecma262.RegExp.Executable.Matcher

@[expose] public section

namespace Ecma262.RegExp.Executable.Total

open Grammar
open Compilation (ClassCode Request)

variable {m : Mode}

/-- Compile for the flags actually in force at the request. Inline
modifiers can change ignoreCase as we descend into a subpattern.
An absent class code is a semantic compilation result. -/
def resolve (m : Mode) (annexB : Bool) : Request → ClassCode m
  | .none => fun _ _ => none
  | .escape esc => fun record d => do
    let ⟨_,v,_⟩ ← compileSet m record.ignoreCase esc annexB
    return (matcher record d v false (fun _ => rfl)).val
  | .bracket cls => fun record d => do
    let ⟨cc,v,_,ok⟩ ← compileClass m record.ignoreCase cls annexB
    return (matcher record d v cc.invert ok).val

theorem resolve_eq (m : Mode) (annexB : Bool) (req : Request) :
    resolve m annexB req = Compilation.resolve annexB req := by
  funext record d
  cases req with
  | none => rfl
  | escape esc =>
    rw [resolve,Compilation.resolve]
    dsimp only
    cases eq : compileSet m record.ignoreCase esc annexB with
    | none =>
      have iff := compileSet_iff m record.ignoreCase esc annexB
      rw [eq] at iff
      cases h : compileToCharSet m record.ignoreCase esc annexB with
      | none => rfl
      | some s => rw [h] at iff; exact False.elim (by have := iff.mpr rfl; contradiction)
    | some hit =>
      obtain ⟨s,v,ok⟩ := hit
      conv => rhs; rw [ok]
      exact congrArg some (matcher record d v false (fun _ => rfl)).property
  | bracket cls =>
    rw [resolve,Compilation.resolve]
    dsimp only
    cases eq : compileClass m record.ignoreCase cls annexB with
    | none =>
      have iff := compileClass_iff m record.ignoreCase cls annexB
      rw [eq] at iff
      cases h : compileCharacterClass m record.ignoreCase cls annexB with
      | none => rfl
      | some cc => rw [h] at iff; exact False.elim (by have := iff.mpr rfl; contradiction)
    | some hit =>
      obtain ⟨cc,v,ok,notInverted⟩ := hit
      conv => rhs; rw [ok]
      exact congrArg some (matcher record d v cc.invert notInverted).property

def emit (pattern : Node) (annexB : Bool) (node : Node)
    (children : List (Compiler m)) : Compiler m :=
  Compilation.step (resolve m annexB (Compilation.request node)) pattern node children

theorem emit_eq (pattern : Node) (annexB : Bool) :
    emit (m := m) pattern annexB = Compilation.emit pattern annexB := by
  funext node children
  rw [emit,resolve_eq]
  rfl

def compileSubpattern (pattern : Node) (annexB : Bool) : Compiler m :=
  pattern.fold (emit pattern annexB)

theorem compileSubpattern_eq (pattern : Node) (annexB : Bool) :
    compileSubpattern (m := m) pattern annexB = RegExp.compileSubpattern pattern annexB := by
  rw [compileSubpattern,emit_eq]
  rfl

def compile (pattern : Node) (annexB : Bool) (record : Record m) : Option (PatternMatcher m) := do
  let body ← compileSubpattern pattern annexB [] record .forward
  return compilePattern record body

theorem compile_eq (pattern : Node) (annexB : Bool) (record : Record m) :
    compile pattern annexB record = RegExp.compile pattern annexB record := by
  rw [compile,compileSubpattern_eq]
  rfl

/-- Preserve the original two layers of Option. A failed assertion,
uncompilable pattern or out-of-range start produces outer none. A
successful compilation and a failed match produce some none. -/
def matchAt (slots : Slots) (s : JSString) (i : Nat) : Option (Option MatchResult) := do
  let mode := modeOf slots.flags
  let fn ← compile slots.pattern slots.annexB slots.record
  if h : i ≤ s.val.length then
    let index := position mode s i h
    let out := fn (characters mode s) index.val (Nat.le_of_lt_succ index.isLt)
    finishMatch s (hasEitherUnicodeFlag mode) out
  else none

theorem matchAt_eq (slots : Slots) (s : JSString) (i : Nat) :
    matchAt slots s i = RegExp.matchAt slots s i := by
  rw [matchAt,compile_eq]
  rfl

def run (slots : Slots) (s : JSString) (i : Nat) :
    Option {result : Option MatchResult // RegExp.matchAt slots s i = some result} :=
  match h : matchAt slots s i with
  | none => none
  | some result => some ⟨result,(matchAt_eq slots s i).symm.trans h⟩

theorem run_eq (slots : Slots) (s : JSString) (i : Nat) :
    (run slots s i).map Subtype.val = RegExp.matchAt slots s i := by
  conv => rhs; rw [← matchAt_eq]
  unfold run
  split <;> symm <;> assumption

end Ecma262.RegExp.Executable.Total
