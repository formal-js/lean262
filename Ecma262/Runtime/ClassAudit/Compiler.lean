module

public import Ecma262.Runtime.ClassAudit.Grammar
public import Ecma262.Runtime.LoopAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces slot Slot)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

variable {r : Realm} {cfg source : Config} {opts : Options} {path : List Nat}
    {tail : Bool} {nt : NT} {ps : List Piece} {ns : List Node}
    {ts : Stream} {ρ : Env} {params : List Argument}

def strictFor (nt : NT) (cfg : Config) : Config :=
  if nt == .ClassExpression || nt == .ClassDeclaration then {cfg with strict := true} else cfg

def Checked (cfg : Config) (nt : NT) (node : Node) : Prop :=
  match nt with
  | .ClassTail => validClassTail node = true
  | .ClassStaticBlockBody => validLabelsFor {cfg with strict := true} node = true
  | _ => True

/-- ClassElementName is the one pass-through case, evaluated at the
parent path, never in tail position. -/
theorem compile_key (child : Node) :
    compile r opts (.production .ClassElementName ts ρ [child]) path cfg tail =
    compile r opts child path cfg false := by
  conv => lhs; unfold compile; rw [Node.fold,Node.foldChildren,Node.foldChildren]
  rfl

theorem invalid_tail (invalid : validClassTail (.production .ClassTail ts ρ ns) = false) :
    compile r opts (.production .ClassTail ts ρ ns) path cfg tail = .error .syntaxError := by
  conv => lhs; unfold compile; rw [Node.fold]; delta compileNode productionPiece; rw [invalid]
  rfl

theorem invalid_labels
    (invalid : validLabelsFor {cfg with strict := true} (.production .ClassStaticBlockBody ts ρ ns) = false) :
    compile r opts (.production .ClassStaticBlockBody ts ρ ns) path cfg tail =
      .error (labelError (.production .ClassStaticBlockBody ts ρ ns)) := by
  conv => lhs; unfold compile; rw [Node.fold]; delta compileNode productionPiece; rw [invalid]
  rfl

theorem compile_at :
    ∀ nt ∈ symbols, nt ≠ .ClassElementName →
    Checked cfg nt (.production nt ts ρ ns) →
    pieces r opts nt ns path (strictFor nt cfg) tail = .ok ps →
    compile r opts (.production nt ts ρ ns) path cfg tail =
      classPiece r (strictFor nt cfg) (.production nt ts ρ ns) path nt ps := by
  simp only [symbols,List.forall_mem_cons,List.not_mem_nil]
  repeat' constructor
  all_goals
    first
    | exact fun _ h => h.elim
    | exact fun h => False.elim (h rfl)
    | intro _ valid found
      simp only [Checked] at valid
      conv =>
        lhs; unfold compile; rw [Node.fold]; delta compileNode productionPiece
        try rw [valid]
        whnf; arg 2; tactic => exact found
      rfl


theorem failed_at :
    ∀ nt ∈ symbols, nt ≠ .ClassElementName →
    Checked cfg nt (.production nt ts ρ ns) →
    pieces r opts nt ns path (strictFor nt cfg) tail = .error err →
    compile r opts (.production nt ts ρ ns) path cfg tail = .error err := by
  simp only [symbols,List.forall_mem_cons,List.not_mem_nil]
  repeat' constructor
  all_goals
    first
    | exact fun _ h => h.elim
    | exact fun h => False.elim (h rfl)
    | intro _ valid found
      simp only [Checked] at valid
      conv =>
        lhs; unfold compile; rw [Node.fold]; delta compileNode productionPiece
        try rw [valid]
        whnf; arg 2; tactic => exact found

theorem parsed_key (d : Parse source .ClassElementName params ts)
    (r : Realm) (opts : Options) (path : List Nat) (cfg : Config) (tail : Bool) :
    ∃ child, (root d).children = [child] ∧
      (slot child = .call .PropertyName ∨ slot child = .call .PrivateIdentifier) ∧
      compile r opts (root d) path cfg tail = compile r opts child path cfg false := by
  have form := shape (by decide) d
  cases d with
  | call _ _ sub _ more =>
    cases more
    change Form .ClassElementName (sub.forest.map slot) at form
    change ∃ child, sub.forest = [child] ∧ _ ∧
      compile r opts (.production .ClassElementName _ _ sub.forest) path cfg tail = _
    generalize sub.forest = ns at *
    have one : ∀ xs, Form .ClassElementName xs → xs = [.call .PropertyName] ∨ xs = [.call .PrivateIdentifier] := by
      intro xs ok
      cases ok <;> simp
    replace form := one _ form
    match ns with
    | [] => simp at form
    | [n] =>
      refine ⟨n,rfl,?_,compile_key _⟩
      simpa using form
    | _ :: _ :: _ => simp at form

end Ecma262.Runtime.ClassAudit
