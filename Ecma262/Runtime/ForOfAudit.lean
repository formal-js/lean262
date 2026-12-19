module

public import Ecma262.Runtime.ForOfAudit.Assembly
public import Ecma262.Runtime.ForOfAudit.Binding
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open Grammar ScriptSyntax
open LoopAudit (Slot slot compile accepted pieces wrapLabels labelledResult)
open StatementErrors (direct)

variable {δ : Dispatch} {r : Realm} {cfg src : Config} {opts : Options} {path : List Nat}
  {tree stmt : Node} {ts : Stream} {params : List Argument} {ps : List Piece}

/-- Restore the syntactic role of a refined assignment pattern for
comparison with the nine primary productions. All other roles retain
their nonterminal or their original terminal spelling. -/
def role : Slot → Slot
  | .call .AssignmentPattern => .call .LeftHandSideExpression
  | other => other

def roles (tree : Node) := (tree.children.map slot).map role

private theorem childSlots {xs ys : List Node} (below : RefinesChildren src xs ys) :
    xs.map slot = ys.map slot := by
  cases below with
  | nil => rfl
  | cons head tail =>
    rw [List.map_cons,List.map_cons,childSlots tail]
    cases head <;> rfl

private theorem symbol_slot {node : Node} {nt : NT} (eq : node.symbol = some nt) :
    slot node = .call nt := by
  cases node <;> simp [Node.symbol] at eq <;> simp [slot,eq]

theorem refined_roles {a b : Node} (loop : a.symbol = some .ForInOfStatement)
    (refineTree : Refines src a b) : roles a = roles b := by
  cases refineTree with
  | unchanged => rfl
  | production below => simp only [roles,Node.children,childSlots below]
  | assignment cover kind _ parse sub rest =>
    have replacement := sub.symbol.symm
    have replacementSlot := symbol_slot (replacement.trans (show (root parse).symbol =
      some .AssignmentPattern from by generalize cover.span = tokens at parse; cases parse with
        | call _ _ _ _ finish => cases finish; rfl))
    simp only [roles,Node.children,List.map_append,List.map_cons,childSlots rest,
      symbol_slot kind,replacementSlot]
    rfl
  | _ => simp [Node.symbol] at loop

private theorem loopRoot (d : Parse src .ForInOfStatement params ts) :
    (root d).symbol = some .ForInOfStatement := by
  cases d with | call _ _ _ _ more => cases more; rfl

theorem refined_shape (d : Parse src .ForInOfStatement params ts)
    (refined : Refines src (root d) tree) :
    (∃ mode form, roles tree = slots mode form ∧
      (mode = .asyncValues → flags src params .Await = true)) ∨
    (src.annexB = true ∧ src.strict = false ∧ roles tree = initialized) := by
  rw [← refined_roles (loopRoot d) refined,roles]
  rcases loop_shape d with ⟨mode,form,shape,enabled⟩|⟨legacy,sloppy,shape⟩
  · rw [shape]
    exact .inl ⟨mode,form,by cases mode <;> cases form <;> rfl,enabled⟩
  · rw [shape]
    exact .inr ⟨legacy,sloppy,rfl⟩

private theorem refinedView {xs : List Node} {env : Env}
    (refined : Refines src (.production .ForInOfStatement ts env xs) tree) :
    ∃ ns, tree = .production .ForInOfStatement ts env ns := by
  cases refined <;> exact ⟨_,rfl⟩

private theorem productionView (d : Parse src .ForInOfStatement params ts)
    (refined : Refines src (root d) tree) :
    ∃ ns, tree = .production .ForInOfStatement ts (flags src params) ns := by
  cases d with
  | call _ _ _ _ more =>
    cases more
    change Refines src (.production .ForInOfStatement _ _ _) _ at refined
    exact refinedView refined

/-- Compilation of an arbitrary fully refined derivation, including
reparsing the cover under the assignment-pattern goal. Each child is
translated at its actual source path. -/
theorem translated (d : Parse src .ForInOfStatement params ts)
    (refined : FullyRefines src (root d) tree)
    (good : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      tree = true)
    (valid : accepted r opts cfg tree = .ok ())
    (children : pieces r opts .ForInOfStatement tree.children path cfg (Tail.functionRoot cfg.strict tree)
      = .ok ps)
    (typing : Typed (roles tree) ps) :
    (∃ mode lhs rhs s, roles tree = slots mode lhs.origin ∧
      (mode = .asyncValues → flags src params .Await = true) ∧ ps = parts mode lhs rhs s ∧
      translateBody r cfg opts tree path =
        if lhs.invalid s then .error .syntaxError else .ok (.body (assembled cfg mode lhs rhs s))) ∨
    (src.annexB = true ∧ src.strict = false ∧ ∃ n init rhs s, ps = annexParts n init rhs s ∧
      translateBody r cfg opts tree path =
        if cfg.strict || cfg.moduleGoal || !(cfg.annexB || r.browser) then .error .syntaxError
        else .ok (.body (initializedForIn n init rhs s))) := by
  have ready : runtimeCoversReady tree = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete refined.complete,refined.complete]
  simp only [translateBody,ready,Bool.not_true,Bool.false_eq_true,ite_false]
  obtain ⟨ns,rfl⟩ := productionView d refined.refines
  rcases refined_shape d refined.refines with ⟨m,f,shape,enabled⟩|⟨annex,sloppy,shape⟩
  · rw [shape] at typing
    obtain ⟨l,e,s,rfl,rfl⟩ := typing.standard
    exact .inl ⟨m,l,e,s,shape,enabled,rfl,compile_standard good valid children⟩
  · rw [shape] at typing
    obtain ⟨n,init,rhs,s,rfl⟩ := typing.annex
    exact .inr ⟨annex,sloppy,n,init,rhs,s,rfl,compile_annex good valid children⟩

private theorem noInitializer {mode : Mode} {form : Origin}
    (shape : roles tree = slots mode form) : direct tree .Initializer = none := by
  apply List.find?_eq_none.mpr
  intro n mem eq
  have tag : Slot.call .Initializer ∈ roles tree := by
    apply List.mem_map.mpr
    exact ⟨_,List.mem_map_of_mem mem,by rw [symbol_slot (eq_of_beq eq)]; rfl⟩
  rw [shape] at tag
  cases mode <;> cases form <;>
    simp [slots,Mode.opening,Origin.slots,Mode.rhs] at tag

theorem labelled_function_error {mode : Mode} {form : Origin}
    (d : Parse src .ForInOfStatement params ts) (refined : Refines src (root d) tree)
    (shape : roles tree = slots mode form) (found : direct tree .Statement = some stmt)
    (bad : isLabelledFunction stmt = true) :
    compile r opts tree path cfg tail = .error .syntaxError := by
  have absent := noInitializer shape
  obtain ⟨ns,rfl⟩ := productionView d refined
  apply compile_error
  simp [accepted,validStatementNode,StatementErrors.checkIteration,Node.symbol,found,absent,bad]
  rfl

theorem invalid_declaration {mode : Mode} {decl : Node}
    (d : Parse src .ForInOfStatement params ts) (refined : Refines src (root d) tree)
    (shape : roles tree = slots mode .lexical)
    (body : direct tree .Statement = some stmt) (header : direct tree .ForDeclaration = some decl)
    (bound : boundNames decl = .ok names)
    (bad : StatementErrors.letName ∈ names ∨ ¬ names.Nodup) :
    compile r opts tree path cfg tail = .error .syntaxError := by
  have absent := noInitializer shape
  have invalid : StatementErrors.validLexicalNames names = false := by
    rcases bad with forbidden|duplicate <;> simp [StatementErrors.validLexicalNames, *]
  obtain ⟨ns,rfl⟩ := productionView d refined
  apply compile_error
  cases eq : isLabelledFunction stmt <;>
    simp [accepted,validStatementNode,StatementErrors.checkIteration,
      Node.symbol,body,header,absent,bound,eq] <;> try rfl
  simp only [Bind.bind,Except.bind,invalid,Bool.false_eq_true,ite_false]
  rfl

theorem lexical_conflict {mode : Mode} {decl : Node}
    (d : Parse src .ForInOfStatement params ts) (refined : Refines src (root d) tree)
    (shape : roles tree = slots mode .lexical)
    (body : direct tree .Statement = some stmt) (header : direct tree .ForDeclaration = some decl)
    (bound : boundNames decl = .ok names) (vars : varDeclaredNames stmt = .ok varNames)
    (conflict : ∃ n, n ∈ names ∧ n ∈ varNames) :
    compile r opts tree path cfg tail = .error .syntaxError := by
  have absent := noInitializer shape
  have clash : names.any varNames.contains = true := by simpa using conflict
  obtain ⟨ns,rfl⟩ := productionView d refined
  apply compile_error
  cases eq : isLabelledFunction stmt <;>
    simp [accepted,validStatementNode,StatementErrors.checkIteration,
      Node.symbol,body,header,absent,bound,vars,eq] <;> try rfl
  cases valid : StatementErrors.validLexicalNames names <;>
    simp only [Bind.bind,Except.bind,valid,Bool.false_eq_true,ite_false,ite_true,clash] <;> rfl

/-- In a synchronous for-of, a throw while acquiring a disposable
iterator value closes the iterator after restoring the caller's scope.
Even a failed return method leaves that original throw pending. -/
theorem acquisition_closes {ctx : ExecutionContext} {tail : ContextStack}
    {kind : DisposeKind} {reason : Value} {decl : Declarative} {it : IteratorRecord}
    {initial h mid final : Heap} {prior v : Value} {n : JSString} {id : EnvId}
    {s : Statement} {w : Option AwaitOp} {labels : List JSString} {strict : Bool}
    (item : next δ r it .iterate initial h (.ok (some v)))
    (top : h.contexts = ctx :: tail) (fresh : h.envs id = none)
    (failed : DeclarationAudit.acquire δ r kind v (waiting ctx tail h id ctx.lexical true n)
      mid (.error (.thrown reason)))
    (env : mid.envs id = some (.declarative decl)) (empty : decl.resources = [])
    (cleanup : DestructuringAudit.cleanup δ it (LoopAudit.restoreHeap ctx mid) final result) :
    Trace δ r ctx.lexical (.lexical n true strict (some kind)) s it .iterate labels w
      prior initial final (.ok (.throw reason)) :=
  exit item (acquisition_throw top fresh failed env empty)
    (by simp [LoopAudit.Advances]) ⟨_,_,cleanup,rfl,rfl⟩

end Ecma262.Runtime.ForOfAudit
