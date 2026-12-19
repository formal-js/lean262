import Ecma262.Runtime.StatementAudit.LabelledPlain
import Checks.LabelAudit

namespace Checks.LabelledSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.StatementAudit
open Labelled
open Checks.FunctionAudit (top)
open Checks.Declarations (y)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def first (n : Node) := n.children.headD (.terminal [])
def item (two : Bool) := first (first (first (root (top two))))
def site (two : Bool) : Site := ⟨first (first (item two)),[0,0,0,0,0],false⟩

/-- The generated trees for `await: function yield(){}` and
`yield: await: function yield(){}` both stop at a plain function. -/
theorem simple (two : Bool) : Plain (site two).tree := by
  cases two
  · refine .function (.mk rfl) ?_
    exact ⟨⟨false,false,_,_,[],_,[],⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,[],fun _ => false,⟨_,_,_⟩,_⟩,
      rfl,rfl,rfl,_,_,rfl⟩
  · refine .more (.mk rfl) (.function (.mk rfl) ?_)
    exact ⟨⟨false,false,_,_,[],_,[],⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,[],fun _ => false,⟨_,_,_⟩,_⟩,
      rfl,rfl,rfl,_,_,rfl⟩

theorem obligations (two : Bool) (r : Realm) (opts : ScriptSyntax.Options) :
    Ready r opts (root (top two)) (item two) (site two) .LabelledStatement :=
  ready_plain (simple two)

theorem top_names (two : Bool) :
    topLevelVarDeclaredNames (item two) = .ok [y] ∧
    topLevelLexicallyDeclaredNames (item two) = .ok [] ∧
    validStatements {annexB := true} false false (root (top two)) = .ok () ∧
    validStatements {} false false (root (top two)) = .error .syntaxError ∧
    validStatements {annexB := true,strict := true} false false (root (top two)) = .error .syntaxError := by
  cases two <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem compiled (r : Realm) (two : Bool) :
    Local {r with browser := true} {} {annexB := true} (item two) (site two) := by
  cases two <;> exact ⟨_,rfl,⟨_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

end Checks.LabelledSupport
