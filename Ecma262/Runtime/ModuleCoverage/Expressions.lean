module

public import Ecma262.Runtime.ModuleCoverage.Expressions.Default

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Expressions
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit ExpressionCoverage StatementAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

private theorem headers_neutral (k : Nat) (rest : List Statement) :
    loop (List.replicate k emptyStatement ++ rest) none = loop rest none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,cons]
    exact ih

theorem sequence_default (r : Realm) (e : Syntax.Expr) (pre post : Nat) :
    (ScriptBody.list (bodies e pre post)).run r = (expressionBody e).run r := by
  change sequence (IR.Stmt.denoteAll r ((bodies e pre post).map ScriptBody.code)) = _
  simp only [IR.Stmt.denoteAll_eq,bodies,List.map_append,List.map_cons,
    List.map_replicate,empty,start,IR.Stmt.denote,ScriptBody.run]
  rw [headers_neutral,cons]
  have suffix : loop (List.replicate post emptyStatement) none = .done (.normal none) := by
    have h := headers_neutral post []
    rw [List.append_nil] at h
    exact h
  simp only [expressionBody,IR.Stmt.denote,ModuleBody.defaultExpression,Bind.bind,pure,Program.bind_assoc]
  have done (k : Completion → Statement) : (Program.done (.normal none)).bind k = k (.normal none) := rfl
  simp only [carry,done,suffix]

private theorem blank (count : Nat) :
    (List.replicate count empty).flatMap blockDecls = [] ∧
      (List.replicate count empty).flatMap ScriptBody.variables = [] := by
  induction count with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [List.replicate_succ,List.flatMap_cons,List.flatMap_cons,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

/-- Header items on either side of a default expression contribute
metadata to the record, but no statements or variable bindings. -/
def defaultCode (r : Realm) (m : ModuleSyntax) (e : Syntax.Expr) : ModuleBody.Code :=
  ⟨m,[.lexical [syntheticDefault] false],[],ModuleBody.evaluation r (expressionBody e)⟩

theorem assembled_default (r : Realm) (m : ModuleSyntax) (e : Syntax.Expr) (pre post : Nat) :
    assembleCode r m (bodies e pre post) = defaultCode r m e := by
  have decls : (bodies e pre post).flatMap blockDecls = [.lexical [syntheticDefault] false] := by
    rw [bodies,List.flatMap_append,List.flatMap_cons,(blank pre).1,(blank post).1]
    rfl
  have vars : (ScriptBody.list (bodies e pre post)).variables = [] := by
    change (bodies e pre post).flatMap ScriptBody.variables = []
    rw [bodies,List.flatMap_append,List.flatMap_cons,(blank pre).2,(blank post).2]
    rfl
  simp only [assembleCode,defaultCode,decls,blockVars,vars,List.filter_nil,List.flatMap_nil,
    ModuleBody.evaluation,sequence_default,List.map_cons,List.map_nil,IR.BlockDecl.denote]

variable {r : Realm} {opts : Options} {n x y : Node} {src : Source}
    {before after : List Node} {h : Heap} {id : ModuleId}

/-- Installation at any fresh module id, with no precondition on
translations. The default expression may occupy any item position.
Its base path, the single synthetic declaration and the actual module
evaluation program are determined before storing the source record. -/
theorem store_default (ok : Accepted .module (sourceFeatures r opts) src n)
    (order : ModuleBody.items n = before ++ x :: after)
    (first : Headers before) (last : Headers after)
    (decl : Declaration x (.defaultExpression y)) (clean : core y = true)
    (fresh : h.modules id = none) (δ : Dispatch) (host : Option Nat) :
    ∃ e m final, translateBody r (ModuleBody.cfg r) opts y [before.length] = .ok (.expr e) ∧
      Metadata (context r opts) y e ∧
      Stored δ r opts src n h final id host (defaultCode r m e) := by
  obtain ⟨xs,doc⟩ := module_text ok.parsed
  obtain ⟨e,expr,md,code⟩ := exact_items ok doc order first last decl clean
  have valid : ∀ b ∈ bodies e before.length after.length, Good b := by
    intro b mem
    rcases List.mem_append.mp mem with pre|post
    · cases (List.mem_replicate.mp pre).2; exact ⟨rfl,rfl⟩
    rcases List.mem_cons.mp post with rfl|tail
    · exact ⟨rfl,rfl⟩
    · cases (List.mem_replicate.mp tail).2; exact ⟨rfl,rfl⟩
  obtain ⟨m,final,saved⟩ := install ok doc code valid fresh δ host
  rw [assembled_default] at saved
  exact ⟨e,m,final,expr,md,saved⟩

end Ecma262.Runtime.ModuleCoverage.Expressions
