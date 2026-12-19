module

public import Ecma262.Runtime.ArrayMethods
public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.Conventions

@[expose] public section

namespace Ecma262.Runtime.Flatten
open ArrayFn
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev State := Nat × List Frame

inductive Action where
  | skip
  | write
  | descend (source : ObjectId) (length : Nat) (depth : Depth)

/-- One source position, before any recursive call. A hole bypasses
both the mapper and the target-index bound. -/
def visit (r : Realm) (target : ObjectId) (f : Frame) (n : Nat) : Program Action := do
  let key ← indexKey f.index
  unless ← hasProperty f.source key do return .skip
  let value ← get f.source key
  let element ← match f.mapper with
    | none => pure value
    | some (fn,receiver) => call fn receiver [value,number f.index,.object f.source]
  if let some depth := f.depth.step then
    if ← isArray element then
      let .object o := element | return ← required none
      return .descend o (← lengthOfArrayLike r o) depth
  if n ≥ 2^53 - 1 then return ← .raise .typeError
  createDataPropertyOrThrow target (← indexKey n) element
  return .write

def advance (f : Frame) := {f with index := f.index + 1}
def nested (o : ObjectId) (len : Nat) (d : Depth) : Frame := {source := o,len,depth := d}

def resume (n : Nat) (f : Frame) (rest : List Frame) : Action → State
  | .skip => (n,advance f :: rest)
  | .write => (n+1,advance f :: rest)
  | .descend o len d => (n,nested o len d :: advance f :: rest)

variable {f : Frame} {fs : List Frame} {n : Nat} {r : Realm} {target : ObjectId}

theorem step (active : f.index < f.len) :
    flattenStep r target (n,f::fs) =
      Program.bind (visit r target f n) (fun a => .done (.inl (resume n f fs a))) := by
  simp only [flattenStep,visit,ite_eq_right (Nat.not_le_of_lt active),callbackAt,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  congr 1; funext k; congr 1; funext present
  cases present
  · rfl
  simp only [↓reduceIte,Program.bind_assoc]
  congr 1; funext v
  obtain ⟨src,len,depth,mapper,i⟩ := f
  cases mapper <;> simp only [Program.bind_assoc] <;> congr 1 <;> funext value
  all_goals have pureCase {α β : Type} (x : α) (k : α → Program β) :
      Program.bind (pure x) k = k x := rfl
  all_goals
    cases depth.step with
    | none => by_cases bound : n ≥ 2^53 - 1 <;> simp only [bound,↓reduceIte,Program.bind_assoc] <;> rfl
    | some d =>
      by_cases bound : n ≥ 2^53 - 1 <;>
        cases value <;> simp only [isArray,bound,Bool.false_eq_true,↓reduceIte,Program.bind_assoc,pureCase] <;>
        first | rfl | (congr 1; funext yes; cases yes <;> simp only [Bool.false_eq_true,↓reduceIte,Program.bind_assoc] <;> rfl)

end Ecma262.Runtime.Flatten
