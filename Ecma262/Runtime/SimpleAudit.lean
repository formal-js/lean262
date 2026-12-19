module

public import Ecma262.Runtime.SimpleAudit.ASI
public import Ecma262.Runtime.SimpleAudit.Compiler
public import Ecma262.Runtime.SimpleAudit.Flags

@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (compile)

variable {δ : Dispatch} {r : Realm} {opts : Options} {cfg source : Config}
    {path : List Nat} {tail : Bool} {args : List Argument} {ts : Grammar.Stream}
    {goal : Goal} {tree : Node} {child : Option Node} {code : Code} {ρ : Env}
    {h final : Heap} {out : Outcome Completion}

/-- The only induction hypotheses needed from an expression are
successful translation at its own position and the expression result
type. For a label these are just local well-formedness and StringValue. -/
def Ready (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool)
    (goal : Goal) (tree : Node) : Prop :=
  match goal with
  | .empty | .debugger => True
  | .expression => ∀ node, tree.children[0]? = some node →
      ∃ e, compile r opts node (0::path) cfg false = .ok (.expr e)
  | .exit .ret => ∀ node, tree.children[1]? = some node → node.symbol = some .Expression →
      ∃ e, compile r opts node (1::path) cfg tail = .ok (.expr e)
  | .exit .brk | .exit .cont => ∀ node, tree.children[1]? = some node →
      node.symbol = some .LabelIdentifier →
      validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal node = true ∧
      ∃ n, identifierStringValue node = some n

theorem ready (layout : Layout goal ρ tree child)
    (valid : Ready r opts cfg path tail goal tree) :
    ∃ code, Children r opts cfg path tail goal child code := by
  cases layout with
  | empty => exact ⟨_,.empty⟩
  | debugger => exact ⟨_,.debugger⟩
  | expression tag _ =>
    obtain ⟨_,ok⟩ := valid _ rfl
    exact ⟨_,.expression ok⟩
  | short x _ _ =>
    cases x
    · exact ⟨_,.short false⟩
    · exact ⟨_,.short true⟩
    · exact ⟨_,.bareReturn⟩
  | long x _ tag _ =>
    cases x
    · obtain ⟨legal,_,value⟩ := valid _ rfl tag
      exact ⟨_,.jump false legal value⟩
    · obtain ⟨legal,_,value⟩ := valid _ rfl tag
      exact ⟨_,.jump true legal value⟩
    · obtain ⟨_,ok⟩ := valid _ rfl tag
      exact ⟨_,.valued ok⟩

def compiled (δ : Dispatch) (r : Realm) (opts : Options) (cfg : Config)
    (path : List Nat) (tail : Bool) (tree : Node) : Effect Completion :=
  fun h final out => ∃ s : ScriptBody, compile r opts tree path cfg tail = .ok (.body s) ∧
    Runs δ h (s.run r) final out

structure Certificate (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (tail : Bool) (goal : Goal) (ρ : Env) (tree : Node) (child : Option Node) (code : Code) : Prop where
  layout : Layout goal ρ tree child
  inputs : Children r opts cfg path tail goal child code
  compiler : compile r opts tree path cfg tail = .ok (.body (code.program ρ))
  execution : ∀ δ, compiled δ r opts cfg path tail tree = code.effect δ r ρ

theorem certify (layout : Layout goal ρ tree child)
    (valid : Ready r opts cfg path tail goal tree) :
    ∃ code, Certificate r opts cfg path tail goal ρ tree child code := by
  obtain ⟨code,inputs⟩ := ready layout valid
  have eq := translated layout inputs
  refine ⟨code,layout,inputs,eq,fun δ => ?_⟩
  funext h final out
  apply propext
  rw [← run_iff]
  constructor
  · rintro ⟨s,ok,run⟩
    rw [eq] at ok
    cases ok
    exact run
  · exact fun run => ⟨_,eq,run⟩

theorem parsed (goal : Goal) (d : Parse source goal.nt args ts)
    (valid : Ready r opts cfg path tail goal (root d)) :
    ∃ child code, Guard goal child.isSome ts ∧ Certificate r opts cfg path tail goal
      (bindArgs source (fun _ => false) args) (root d) child code := by
  obtain ⟨child,layout,guard⟩ := generated goal d
  obtain ⟨code,proof⟩ := certify layout valid
  exact ⟨child,code,guard,proof⟩

/-- Source-to-execution correspondence for a fully refined text.
The production spans seen by the compiler contain only original tokens.
The terminal semicolon used for evaluation may have been inserted. -/
theorem text (goal : Goal) (d : ASI.RefinedText source goal.nt args src tree)
    (valid : Ready r opts cfg path tail goal tree) :
    ∃ child code, Certificate r opts cfg path tail goal
      (bindArgs source (fun _ => false) args) tree child code ∧
      ∃ tokens marks, ∃ parse : Parse source goal.nt args tokens,
        ASI.Steps source goal.nt args [] tree.span tokens marks (ASI.roles .other parse) ∧
        Guard goal child.isSome tokens := by
  obtain ⟨child,layout,_,tokens,marks,parse,steps,rfl,guard⟩ := from_text goal d
  obtain ⟨code,proof⟩ := certify layout valid
  exact ⟨child,code,proof,tokens,marks,parse,steps,guard⟩

theorem compiled_async_return {e : Syntax.Expr}
    (cert : Certificate r opts cfg path tail (.exit .ret) ρ tree child (.returning (some e)))
    (mode : asyncMode ρ = true) :
    compiled δ r opts cfg path tail tree h final out ↔
      (∃ error, evaluateValue δ r (e.eval r) h final (.error error) ∧ out = .error error) ∨
      ∃ mid v error, evaluateValue δ r (e.eval r) h mid (.ok v) ∧
        Runs δ mid (Interfaces.prepareAwait r v) final (.error error) ∧ out = .error error := by
  rw [cert.execution,← run_iff]
  simp only [Code.program,mode,ite_true]
  exact async_run

theorem jump_value (inputs : Children r opts cfg path tail goal child (.jump cont label)) :
    label = target child := by
  cases inputs with
  | short => rfl
  | jump _ _ value => exact value.symm

theorem compiled_jump (cert : Certificate r opts cfg path tail (.exit (jumpExit cont)) ρ tree
    child (.jump cont label)) :
    label = target child ∧
    (compiled δ r opts cfg path tail tree h final out ↔
      final = h ∧ out = .ok (if cont then .continueLoop none label else .breakLoop none label)) := by
  constructor
  · exact jump_value cert.inputs
  · rw [cert.execution]
    cases cont <;> rfl

end Ecma262.Runtime.SimpleAudit
