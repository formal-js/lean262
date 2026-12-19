module

public import Ecma262.Runtime.ParameterAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax
open DeclarationAudit (compile)

def counts (p : Parameter) : Bool := !p.isRest && p.initializer.isNone

def flags (node : Node) : List Bool :=
  if node.symbol == some .AsyncArrowBindingIdentifier then [true]
  else if node.symbol == some .ArrowParameters &&
      node.children.any (fun n => n.symbol == some .BindingIdentifier) then [true]
  else (formalItems node).map (fun n => n.symbol == some .FormalParameter && !formalHasInitializer n)

def count (ps : List Parameter) : Nat := (ps.takeWhile counts).length

theorem count_nil : count [] = 0 := rfl

theorem count_cons (p : Parameter) (ps : List Parameter) :
    count (p :: ps) = if p.isRest || p.initializer.isSome then 0 else count ps + 1 := by
  rcases p with ⟨_,_|_,_|_⟩|⟨_,_|_,_|_⟩ <;> simp [count,counts,Parameter.isRest,Parameter.initializer]

theorem count_map (f : α → Bool) (xs : List α) :
    ((xs.map f).takeWhile id).length = (xs.takeWhile f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : f x <;> simp [List.takeWhile,eq,ih]

theorem expected (node : Node) :
    expectedArgumentCount node = ((flags node).takeWhile id).length := by
  unfold expectedArgumentCount flags
  split
  · rfl
  split
  · rfl
  exact (count_map _ _).symm

/-- HasInitializer is about a whole FormalParameter, not initializers
nested inside a pattern or inside a function expression. -/
def hasInitializer (ps : List Parameter) := ps.any fun p => p.initializer.isSome

theorem count_snoc (ps : List Parameter) (p : Parameter) :
    count (ps ++ [p]) =
      if ps.any Parameter.isRest || hasInitializer ps || p.isRest || p.initializer.isSome
      then count ps else count ps + 1 := by
  induction ps with
  | nil => simp [count_cons,hasInitializer,count_nil]
  | cons first ps ih =>
    rw [List.cons_append,count_cons,count_cons first ps,ih]
    simp only [hasInitializer,List.any_cons]
    by_cases a : first.isRest = true <;> by_cases b : first.initializer.isSome = true <;>
      simp only [Bool.or_eq_true,a,b,Bool.false_eq_true,true_or,false_or,or_true,ite_true,ite_false] <;>
      split <;> rfl

def demand (strict : Bool) (nt : NT) (tree : Node) : Bool :=
  match nt with
  | .FormalParameters => GeneratorDefinition.requiresUniqueParameters strict tree
  | .UniqueFormalParameters | .PropertySetParameterList | .ArrowFormalParameters
  | .ArrowParameters | .AsyncArrowHead | .AsyncArrowBindingIdentifier => true
  | _ => false

def uniqueAt (strict : Bool) (nt : NT) (f : Frame) : Bool :=
  demand strict nt (f.node nt)

def checked (unique : Bool) (ps : List Parameter) : Syntax.Translation Piece :=
  if unique && !decide (parameterNames ps).Nodup then .error .syntaxError else .ok (.params ps)

def listCondition (nt : NT) (ps : List Parameter) : Prop :=
  match nt with
  | .FormalParameter | .FormalParameterList => ps ≠ [] ∧ ps.any Parameter.isRest = false
  | .FunctionRestParameter => ps.any Parameter.isRest = true
  | _ => True

structure Metadata (nt : NT) (f : Frame) (ps : List Parameter) : Prop where
  bound : boundNames (f.node nt) = .ok (parameterNames ps)
  simple : SourceCode.simpleParameters (f.node nt) = simpleParameters ps
  shape : flags (f.node nt) = ps.map counts
  condition : listCondition nt ps

structure Compiled (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (f : Frame) (ps : List Parameter) : Prop extends Metadata nt f ps where
  program : compile r opts cfg path (f.node nt) = checked (uniqueAt cfg.strict nt f) ps

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {nt : NT} {f : Frame} {ps : List Parameter}

theorem Metadata.length (facts : Metadata nt f ps) :
    expectedArgumentCount (f.node nt) = count ps := by
  rw [expected,facts.shape,count_map]; rfl

theorem Compiled.accepted (ok : Compiled r opts cfg path nt f ps) :
    compile r opts cfg path (f.node nt) = .ok (.params ps) ↔
      (uniqueAt cfg.strict nt f = true → (parameterNames ps).Nodup) := by
  rw [ok.program]
  simp [checked]

theorem Compiled.duplicate (ok : Compiled r opts cfg path nt f ps) :
    compile r opts cfg path (f.node nt) = .error .syntaxError ↔
      uniqueAt cfg.strict nt f = true ∧ ¬(parameterNames ps).Nodup := by
  rw [ok.program]
  simp [checked]

end Ecma262.Runtime.ParameterAudit
