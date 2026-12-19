import Ecma262.Runtime.Script
import Ecma262.Runtime.Laws

namespace Checks.LegacyFor
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ScriptSyntax

def parts (n : JSString) (init rhs : Syntax.Expr) (body : ScriptBody) : List Piece :=
  [.word [102,111,114],.word [40],.word [118,97,114],.name n,.expr init,.word [105,110],
    .expr rhs,.word [41],.body body]

theorem enabled (r : Realm) (n : JSString) (init rhs : Syntax.Expr) (body : ScriptBody) :
    production r {annexB := true} {} .ForInOfStatement (parts n init rhs body) =
      .ok (.body (initializedForIn n init rhs body)) := by rfl

theorem strict_rejects (r : Realm) (n : JSString) (init rhs : Syntax.Expr) (body : ScriptBody) :
    production r {strict := true, annexB := true} {} .ForInOfStatement (parts n init rhs body) =
      .error .syntaxError := by rfl

theorem null_still_assigns (r : Realm) (n : JSString) (init : Syntax.Expr) (body : ScriptBody)
    (δ : Dispatch) (h h₁ h₂ h₃ : Heap) (ref : Reference) (value : Value)
    (resolved : Runs δ h (resolveBinding n false) h₁ (.ok ref))
    (computed : Runs δ h₁ ((init.rhs r).evaluate r (some n)) h₂ (.ok value))
    (assigned : Runs δ h₂ (putValue r (.ref ref) value) h₃ (.ok ())) :
    Runs δ h ((initializedForIn n init {code := .literal .null} body).run r)
      h₃ (.ok (.normal (some .undefined))) := by
  simp only [initializedForIn,ScriptSyntax.loopBody,ScriptBody.run,IR.Stmt.denote,IR.Labelled.denote,
    breakable,bind,Program.bind_assoc]
  apply Runs.bind_normal resolved
  apply Runs.bind_normal computed
  apply Runs.bind_normal assigned
  exact .done

theorem empty_pattern (strict : Bool) (decl body : ScriptBody)
    (empty : decl.lexical = []) :
    ∃ out, forStatement strict [.word [102,111,114],.word [40],.body decl,.word [59],
      .word [41],.body body] = .ok out := by
  simp [forStatement,forTail,empty]
  exact ⟨_,rfl⟩

end Checks.LegacyFor
