module

public import Ecma262.Runtime.ClassAudit.Closure

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (compile pieces slot)
open ArgumentAudit (followed_assoc followed_done)

variable {r : Realm} {cfg source : Config} {opts : Options} {path : List Nat}
    {tail : Bool} {ps : List Piece} {ts : Stream} {params : List Argument}

theorem run_expr_value (δ : Dispatch) (r : Realm) (source : Grammar.Source)
    (heritage : Option IR.Code) (elements : List IR.ClassElement) (flags : SourceFlags)
    (binding : Option JSString) :
    run δ (evalValue r ((classExpression source heritage elements flags binding).eval r)) =
      expression δ (IR.classSyntax r source heritage elements flags) binding none := by
  rw [classExpression_eval]
  simp only [evalValue,Bind.bind,pure,run_bind,
    run_expression,run_value,run_done,
    followed_assoc,followed_success,ReferenceRecords.valueOf,ReferenceRecords.get,followed_done]

theorem anonymous_named (δ : Dispatch) (r : Realm) (source : Grammar.Source)
    (heritage : Option IR.Code) (elements : List IR.ClassElement) (flags : SourceFlags) :
    ∃ named, (classExpression source heritage elements flags none).named r = some named ∧
      ∀ name, run δ (named name) =
        expression δ (IR.classSyntax r source heritage elements flags) none (some name) := by
  rw [classExpression_named]
  exact ⟨_,rfl,fun _ => run_expression _ _ _⟩

/-- Class declarations compile their identifier and class tail in strict
mode. The class source, selected constructor, and remaining element order
agree with the parse. Only a Default context permits an anonymous declaration. -/
theorem ecmaDeclaration (d : Parse source .ClassDeclaration params ts)
    (children : pieces r opts .ClassDeclaration (root d).children path {cfg with strict := true} tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) (origins : Origins (root d).children ps)
    (initialRealm : Realm) (host : Host) (policy : Option Sort.Policy) :
    let dispatch := ecmaDispatch initialRealm opts host policy
    ∃ n h es,
      let tree := syntaxTree r cfg (root d) h es
      ps = kw :: bindingPiece n ++ [Piece.classTail h es] ∧
      Corresponds tree (root d) ∧
      (n = none → bindArgs source (fun _ => false) params .Default = true) ∧
      compile r opts (root d) path cfg tail = .ok (.body (body cfg (root d) h es n)) ∧
      ∀ heap final out, Runs dispatch heap ((body cfg (root d) h es n).run r) final out ↔
        declaration dispatch r tree n heap final out := by
  intro dispatch
  obtain ⟨out,rule,compiled⟩ := parsed (cfg := cfg) (by decide) (by decide) d trivial children types
  have src := nested_source (by decide) d origins
  cases rule with
  | decl n =>
    refine ⟨n,_,_,rfl,corresponds src,?_,compiled,?_⟩
    · intro anon
      subst n
      apply anonymous_default d
      simpa [bindingPiece] using types.length
    · intro heap final out
      exact Iff.of_eq (congrFun (congrFun (congrFun (run_declaration _ _ _) heap) final) out)

theorem ecmaExpression (d : Parse source .ClassExpression params ts)
    (children : pieces r opts .ClassExpression (root d).children path {cfg with strict := true} tail = .ok ps)
    (types : Inputs ((root d).children.map slot) ps) (origins : Origins (root d).children ps)
    (initialRealm : Realm) (host : Host) (policy : Option Sort.Policy) :
    let dispatch := ecmaDispatch initialRealm opts host policy
    ∃ n h es,
      let tree := syntaxTree r cfg (root d) h es
      ps = kw :: bindingPiece n ++ [Piece.classTail h es] ∧
      Corresponds tree (root d) ∧
      let code := classExpression (sourceText (root d).span) h es (.ofConfig {cfg with strict := true}) n
      compile r opts (root d) path cfg tail = .ok (.expr code) ∧
      ∀ heap final out, Runs dispatch heap (evalValue r (code.eval r)) final out ↔
        expression dispatch tree n none heap final out := by
  intro dispatch
  obtain ⟨out,rule,compiled⟩ := parsed (cfg := cfg) (by decide) (by decide) d trivial children types
  have src := nested_source (by decide) d origins
  cases rule with
  | expr n =>
    refine ⟨n,_,_,rfl,corresponds src,compiled,?_⟩
    intro heap final out
    exact Iff.of_eq (congrFun (congrFun (congrFun (run_expr_value _ _ _ _ _ _ _) heap) final) out)

end Ecma262.Runtime.ClassAudit
