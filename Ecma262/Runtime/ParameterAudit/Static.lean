module

public import Ecma262.Runtime.ParameterAudit.Heads
public import Ecma262.Runtime.ParameterAudit.Refinement

@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax

variable {r : Realm} {opts : Options} {cfg src : Config} {path : List Nat}
    {nt : NT} {tree body : Node} {f : Frame} {ps : List Parameter}

theorem Layout.noTail (shape : Layout nt f) :
    Tail.functionRoot strict (f.node nt) = false := by
  cases shape <;> simp [Tail.functionRoot,Frame.node,Node.symbol]

theorem Compiled.translation (proof : Compiled r opts cfg path nt f ps)
    (shape : Layout nt f) (ready : runtimeCoversReady (f.node nt) = true) :
    translateBody r cfg opts (f.node nt) path = checked (uniqueAt cfg.strict nt f) ps := by
  rw [translateBody,ready,shape.noTail]
  exact proof.program

theorem Compiled.names_valid (proof : Compiled r opts cfg path nt f ps)
    (shape : Layout nt f) (ready : runtimeCoversReady (f.node nt) = true)
    (compiled : translateBody r cfg opts (f.node nt) path = .ok (.params qs)) :
    ps = qs ∧ (uniqueAt cfg.strict nt f = true → (parameterNames qs).Nodup) := by
  rw [proof.translation shape ready] at compiled
  unfold checked at compiled
  split at compiled
  · contradiction
  · cases compiled
    rename_i good
    simpa using good

/-- For a list without rest, this is the recursive ExpectedArgumentCount
step, with the two HasInitializer tests from the draft. -/
theorem Metadata.snoc (facts : Metadata .FormalParameterList f ps) (p : Parameter)
    (ordinary : p.isRest = false) :
    count (ps ++ [p]) =
      if hasInitializer ps || p.initializer.isSome then count ps else count ps + 1 := by
  have noRest : ps.any Parameter.isRest = false := facts.condition.2
  rw [count_snoc,ordinary,noRest]
  simp

/-- Static validation at the enclosing definition. The local directive
test is separate from strictness inherited from the outer definition.
Lexical conflicts use the entire concatenated list of bound names. -/
theorem Metadata.definition (facts : Metadata nt f ps) (strict unique : Bool)
    (locals : lexicallyDeclaredNames body = .ok names) :
    SourceCode.checkParameters strict unique (f.node nt) body =
      if hasUseStrictDirective body && !simpleParameters ps then .error .syntaxError
      else if (unique || GeneratorDefinition.requiresUniqueParameters
          (strict || hasUseStrictDirective body) (f.node nt)) && !decide (parameterNames ps).Nodup
        then .error .syntaxError
      else if (parameterNames ps).any names.contains then .error .syntaxError
      else .ok () := by
  unfold SourceCode.checkParameters
  rw [facts.simple,facts.bound,locals]
  by_cases directive : (hasUseStrictDirective body && !simpleParameters ps) = true
  · simp only [directive,ite_true]; rfl
  simp only [directive,Bind.bind,Except.bind]
  by_cases demand : (unique || GeneratorDefinition.requiresUniqueParameters
        (strict || hasUseStrictDirective body) (f.node nt)) = true <;>
    by_cases ok : (parameterNames ps).Nodup <;>
    simp only [demand,ok,decide_true,decide_false,Bool.and_false,Bool.not_true,
      Bool.not_false,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_true,ite_false] <;>
    first | rfl | split <;> rfl

theorem Metadata.directive_error (facts : Metadata nt f ps) (strict unique : Bool)
    (directive : hasUseStrictDirective body = true) (complex : simpleParameters ps = false) :
    SourceCode.checkParameters strict unique (f.node nt) body = .error .syntaxError := by
  unfold SourceCode.checkParameters
  rw [facts.simple,directive,complex]
  rfl

theorem Metadata.lexical_error (facts : Metadata nt f ps) (strict unique : Bool)
    (locals : lexicallyDeclaredNames body = .ok names)
    (conflict : ∃ name, name ∈ parameterNames ps ∧ name ∈ names) :
    SourceCode.checkParameters strict unique (f.node nt) body = .error .syntaxError := by
  have found : (parameterNames ps).any names.contains = true := by simpa using conflict
  rw [facts.definition strict unique locals]
  simp [found]

theorem Metadata.requires_unique (facts : Metadata nt f ps) (strict : Bool)
    (duplicates : ¬(parameterNames ps).Nodup) :
    SourceCode.checkParameters strict true (f.node nt) body = .error .syntaxError := by
  unfold SourceCode.checkParameters
  rw [facts.bound]
  by_cases directive : (hasUseStrictDirective body && !SourceCode.simpleParameters (f.node nt)) = true <;>
    simp only [directive,Bool.true_or,ite_true,Bind.bind,Except.bind,duplicates,ite_false] <;> rfl

end Ecma262.Runtime.ParameterAudit
