module

public import Ecma262.Runtime.ParameterAudit.Elements

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax
open DeclarationAudit (compile children_cons children_nil terminal)

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {ts c : Stream} {ρ : Env} {x xs : Frame} {ps qs : List Parameter}

def requiredItem (n : Node) := n.symbol == some NT.FormalParameter && !formalHasInitializer n

theorem checked_eq (strict unique trailing : Bool) (ps : List Parameter) :
    (if validParameterNames strict unique ps trailing then Except.ok (Piece.params ps)
      else .error Syntax.Gap.syntaxError) =
      checked (requiresUniqueParameterNames strict unique ps trailing) ps := by
  simp only [checked,validParameterNames]
  by_cases needed : requiresUniqueParameterNames strict unique ps trailing = true <;>
    by_cases h : (parameterNames ps).Nodup <;> simp [needed,h]

private theorem joined_names {y z : Node}
    (left : boundNames y = .ok (parameterNames ps))
    (right : boundNames z = .ok (parameterNames qs)) :
    (show ModuleResult (List JSString) from do
      return (← boundNames y) ++ (← boundNames z)) = .ok (parameterNames (ps ++ qs)) := by
  rw [left,right]
  simp only [parameterNames,List.flatMap_append]; rfl

theorem Compiled.first (last : Compiled r opts cfg (0::path) .FormalParameter x ps) :
    Compiled r opts cfg path .FormalParameterList ⟨ts,ρ,[x.node .FormalParameter]⟩ ps := by
  refine ⟨⟨last.bound,last.simple,?_,last.condition⟩,?_⟩
  · change (formalItems (x.node .FormalParameter) ++ []).map requiredItem = _
    rw [List.append_nil]; exact last.shape
  · have child : compile r opts cfg (0::path) (x.node .FormalParameter) = .ok (.params ps) :=
      last.program
    erw [compile_node (nt := .FormalParameterList) (by decide) (children_cons child children_nil)]
    rfl

theorem Compiled.more (prior : Compiled r opts cfg (0::path) .FormalParameterList xs ps)
    (last : Compiled r opts cfg (2::path) .FormalParameter x qs) :
    Compiled r opts cfg path .FormalParameterList
      ⟨ts,ρ,[xs.node .FormalParameterList,.terminal c,x.node .FormalParameter]⟩ (ps ++ qs) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · exact joined_names prior.bound last.bound
  · change (SourceCode.simpleParameters (xs.node .FormalParameterList) &&
      SourceCode.simpleParameters (x.node .FormalParameter)) = _
    rw [prior.simple,last.simple]
    exact (List.all_append).symm
  · change (formalItems (xs.node .FormalParameterList) ++
      (formalItems (x.node .FormalParameter) ++ [])).map requiredItem = _
    rw [List.append_nil,List.map_append,List.map_append]
    congr 1
    · exact prior.shape
    · exact last.shape
  · have ⟨ne,first⟩ := prior.condition
    have ⟨_,second⟩ := last.condition
    simp [listCondition,List.any_append,first,second,ne]
  · have left : compile r opts cfg (0::path) (xs.node .FormalParameterList) = .ok (.params ps) :=
      prior.program
    have right : compile r opts cfg (2::path) (x.node .FormalParameter) = .ok (.params qs) :=
      last.program
    erw [compile_node (nt := .FormalParameterList) (by decide)
      (children_cons left (children_cons terminal (children_cons right children_nil)))]
    rfl

theorem empty : Compiled r opts cfg path .FormalParameters ⟨ts,ρ,[]⟩ [] := by
  refine ⟨⟨rfl,rfl,rfl,trivial⟩,?_⟩
  erw [compile_node (nt := .FormalParameters) (by decide) children_nil]
  cases cfg.strict <;> rfl

theorem Compiled.plain (list : Compiled r opts cfg (0::path) .FormalParameterList xs ps) :
    Compiled r opts cfg path .FormalParameters ⟨ts,ρ,[xs.node .FormalParameterList]⟩ ps := by
  refine ⟨⟨list.bound,list.simple,?_,trivial⟩,?_⟩
  · change (formalItems (xs.node .FormalParameterList) ++ []).map requiredItem = _
    rw [List.append_nil]; exact list.shape
  · have left : compile r opts cfg (0::path) (xs.node .FormalParameterList) = .ok (.params ps) :=
      list.program
    erw [compile_node (nt := .FormalParameters) (by decide) (children_cons left children_nil)]
    change (if validParameterNames cfg.strict false ps false then Except.ok (Piece.params ps)
      else .error Syntax.Gap.syntaxError) = checked
        (cfg.strict || false || !SourceCode.simpleParameters (xs.node .FormalParameterList)) ps
    rw [checked_eq,list.simple]
    have ⟨ne,noRest⟩ := list.condition
    have nonempty : ps.isEmpty = false := by cases ps <;> simp_all
    simp [requiresUniqueParameterNames,noRest,nonempty]

theorem Compiled.trailing (list : Compiled r opts cfg (0::path) .FormalParameterList xs ps)
    (comma : spelling c = [44]) :
    Compiled r opts cfg path .FormalParameters ⟨ts,ρ,[xs.node .FormalParameterList,.terminal c]⟩ ps := by
  refine ⟨⟨list.bound,list.simple,?_,trivial⟩,?_⟩
  · change (formalItems (xs.node .FormalParameterList) ++ []).map requiredItem = _
    rw [List.append_nil]; exact list.shape
  · have left : compile r opts cfg (0::path) (xs.node .FormalParameterList) = .ok (.params ps) :=
      list.program
    erw [compile_node (nt := .FormalParameters) (by decide)
      (children_cons left (children_cons terminal children_nil)),comma]
    change (if validParameterNames cfg.strict false ps true then Except.ok (Piece.params ps)
      else .error Syntax.Gap.syntaxError) = checked (cfg.strict || false || false) ps
    rw [checked_eq]
    simp [requiresUniqueParameterNames]

theorem Compiled.onlyRest (last : Compiled r opts cfg (0::path) .FunctionRestParameter x ps) :
    Compiled r opts cfg path .FormalParameters ⟨ts,ρ,[x.node .FunctionRestParameter]⟩ ps := by
  refine ⟨⟨last.bound,last.simple,?_,trivial⟩,?_⟩
  · change (formalItems (x.node .FunctionRestParameter) ++ []).map requiredItem = _
    rw [List.append_nil]; exact last.shape
  · have child : compile r opts cfg (0::path) (x.node .FunctionRestParameter) = .ok (.params ps) :=
      last.program
    erw [compile_node (nt := .FormalParameters) (by decide) (children_cons child children_nil)]
    change (if validParameterNames cfg.strict false ps false then Except.ok (Piece.params ps)
      else .error Syntax.Gap.syntaxError) = checked (cfg.strict || false || false) ps
    have rest : ps.any Parameter.isRest = true := last.condition
    rw [checked_eq]
    simp [requiresUniqueParameterNames,rest]

theorem Compiled.withRest (prior : Compiled r opts cfg (0::path) .FormalParameterList xs ps)
    (comma : spelling c = [44])
    (last : Compiled r opts cfg (2::path) .FunctionRestParameter x qs) :
    Compiled r opts cfg path .FormalParameters
      ⟨ts,ρ,[xs.node .FormalParameterList,.terminal c,x.node .FunctionRestParameter]⟩ (ps ++ qs) := by
  have rest : qs.any Parameter.isRest = true := last.condition
  refine ⟨⟨?_,?_,?_,trivial⟩,?_⟩
  · exact joined_names prior.bound last.bound
  · change false = _
    have nonsimple : false = simpleParameters qs := last.simple
    unfold simpleParameters at nonsimple ⊢
    rw [List.all_append,← nonsimple,Bool.and_false]
  · change (formalItems (xs.node .FormalParameterList) ++
      (formalItems (x.node .FunctionRestParameter) ++ [])).map requiredItem = _
    rw [List.append_nil,List.map_append,List.map_append]
    congr 1
    · exact prior.shape
    · exact last.shape
  · have left : compile r opts cfg (0::path) (xs.node .FormalParameterList) = .ok (.params ps) :=
      prior.program
    have right : compile r opts cfg (2::path) (x.node .FunctionRestParameter) = .ok (.params qs) :=
      last.program
    erw [compile_node (nt := .FormalParameters) (by decide)
      (children_cons left (children_cons terminal (children_cons right children_nil))),comma]
    change (if validParameterNames cfg.strict false (ps ++ qs) false then Except.ok (Piece.params (ps ++ qs))
      else .error Syntax.Gap.syntaxError) = checked (cfg.strict || false || false) (ps ++ qs)
    rw [checked_eq]
    simp [requiresUniqueParameterNames,List.any_append,rest]

end Ecma262.Runtime.ParameterAudit
