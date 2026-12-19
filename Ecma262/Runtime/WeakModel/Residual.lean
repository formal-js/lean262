module

public import Ecma262.Runtime.WeakModel.Search

@[expose] public section

namespace Ecma262.Runtime.WeakModel
open WeakProcessing Query

/-- Explicit residual syntax with no Lean callback in a control transfer.
An operand is either a fixed supplied value or the value just dereferenced.
The branch distinguishes undefined from all other values. Its test cannot
distinguish two object identities or two symbol identities. -/
inductive OperandSource where
  | constant (v : Value)
  | result

def OperandSource.read (last : Value) : OperandSource → Value
  | .constant x => x
  | .result => last

inductive Residual where
  | quiet
  | equal (x y : OperandSource)
  | get (receiver key : OperandSource)
  | branch (receiver : OperandSource) (empty present : Residual)

namespace Residual

def compile (last : Value) : Residual → Query
  | .quiet => .quiet
  | .equal x y => .equal (x.read last) (y.read last)
  | .get recv k => .get (recv.read last) (k.read last)
  | .branch recv empty present => .deref (recv.read last) fun result =>
      if result = .undefined then compile result empty else compile result present

/-- The ordinary operations with an observable final result, prior to
introducing any mask. The intermediate strict comparison against
undefined is only a test of whether dereferencing returned a value. -/
def ordinary (r : Realm) (last : Value) : Residual → Program Value
  | .quiet => .done .undefined
  | .equal x y => do
    return .boolean (← compareExpression r (.done (.value (x.read last))) .strict
      (.done (.value (y.read last))))
  | .get recv k => ClosureIterators.mapMethod r .get (recv.read last) [k.read last]
  | .branch recv empty present => do
    let result ← weakMethod r .deref (recv.read last) []
    if ← compareExpression r (.done (.value result)) .strict (.done (.value .undefined))
    then ordinary r result empty
    else ordinary r result present

theorem guard (r : Realm) (u : Value) :
    compareExpression r (.done (.value u)) .strict (.done (.value .undefined)) =
      .done (decide (u = .undefined)) := by cases u <;> rfl

theorem translated (p : Residual) (r : Realm) (last : Value) :
    (p.compile last).program r [] = p.ordinary r last := by
  induction p generalizing last with
  | quiet | equal | get => rfl
  | branch recv empty present left right =>
    rw [compile,ordinary_prefix,ordinary]
    change Program.bind (weakRefPrototypeDeref (recv.read last)) _ =
      Program.bind (weakRefPrototypeDeref (recv.read last)) _
    apply congrArg (Program.bind (weakRefPrototypeDeref (recv.read last)))
    funext u
    rw [guard]
    simp only [Bind.bind,Program.done,Program.bind,decide_eq_true_eq]
    by_cases h : u = .undefined
    · simp only [h,↓reduceIte,left]
    · simp only [h,↓reduceIte,right]

variable {s : Site} {p : Residual} {w : World} {v : Value} {f : Heap} {out : Outcome Value}

/-- With no masking, the possible delivered results coincide with real
runtime results even when a dereference or Map.get throws. -/
theorem results_iff (unmasked : Compatible (s.dispatch s.agent) []) :
    (∃ t seen, Hypothetical (s.code (some (p.compile .undefined))) w [] t ∧
      Delivered s t f out seen) ↔
      Runs (s.dispatch s.agent) (w s.agent) (p.ordinary s.realm .undefined) f out := by
  rw [delivers_iff,←translated,program_iff _ (oblivious_compatible _ _),program_iff _ unmasked]
  rfl

/-- Executable decision of whether a given registration survives
every allowed sweep in this residual computation. -/
theorem registration {agents : List Nat} (allAgents : Covers w agents)
    {a : Nat} {o : ObjectId} {c : Cell} {reg : FinalizationSlots}
    {cell : FinalizationCell} {i : Nat}
    (atObj : (w a).objects o = some c)
    (slot : c.finalization = some reg) (atCell : reg.cells[i]? = some cell)
    (target : cell.target = some v) :
    Query.individual s w (p.compile .undefined) agents (s.names.name a v) = true ↔
      ∀ sweep : Sweep (s.code (some (p.compile .undefined))) w,
        targetOf (sweep.clear sweep.requests a) (o,i) = some v :=
  (Query.individual_iff allAgents).trans (registration_iff atObj slot atCell target)

end Residual
end Ecma262.Runtime.WeakModel
