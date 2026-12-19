module

public import Ecma262.Runtime.ModuleCoverage.Functions.Support

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Functions
open Grammar SourceCode ScriptSyntax AnnexC ExportAudit
open ExpressionCoverage (occurrence_append)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {path : List Nat} {n x : Node} {src : Source}
  {a : Article} {articles : List Article} {i : Nat}

namespace Wrappers

def hoist (check : Node → Bool) : Node → Bool
  | .production .HoistableDeclaration _ _ [x] => check x
  | _ => false

def declaration (check : Node → Bool) : Node → Bool
  | .production .Declaration _ _ [x] => hoist check x
  | _ => false

/-- Ordinary declaration items, named exports and default exports pass
different wrappers to the module compiler. Anonymous declarations get
their permission from the actual production in the accepted module. -/
def supported (check : Node → Bool) : Node → Bool
  | .production .StatementListItem _ _ [d]
  | .production .ExportDeclaration _ _ [.terminal _,d] => declaration check d
  | .production .ExportDeclaration _ _ [.terminal _,.terminal _,h] => hoist check h
  | _ => false

def CompilesAt (r : Realm) (opts : Options) (n : Node) (check : Node → Bool) :=
  ∀ {path x}, occurrence n path = some x → check x = true → Compiles r opts x

variable {check : Node → Bool}

theorem hoist_compiles (pass : CompilesAt r opts n check)
    (found : occurrence n path = some x) (test : hoist check x = true) : Compiles r opts x := by
  unfold hoist at test
  split at test
  · apply wrap (by decide)
    exact pass (occurrence_append found (suffix := [0]) rfl) test
  · contradiction

theorem declaration_compiles (pass : CompilesAt r opts n check)
    (found : occurrence n path = some x) (test : declaration check x = true) :
    Compiles r opts x := by
  unfold declaration at test
  split at test
  · apply wrap (by decide)
    exact hoist_compiles pass (occurrence_append found (suffix := [0]) rfl) test
  · contradiction

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (pass : CompilesAt r opts n check) (test : supported check a.node = true) : Ready r opts i a := by
  obtain ⟨⟨_,item⟩,position⟩ := Expressions.at_item doc member
  cases item with
  | imported => contradiction
  | ordinary =>
    simp only [Article.node,supported] at test
    split at test
    · rename_i eq
      cases eq
      refine ⟨⟨_,_,_,rfl⟩,Compiles.statement ok position (wrap (by decide) ?_) i⟩
      exact declaration_compiles pass (occurrence_append position (suffix := [0]) rfl) test
    all_goals first | contradiction | rename_i eq; cases eq
  | exported decl =>
    cases decl with
    | fromModule | withAttributes | defaultExpression => contradiction
    | localList named => cases named <;> contradiction
    | direct =>
      apply Compiles.statement ok (occurrence_append position (suffix := [1]) rfl) _ i
      exact declaration_compiles pass (occurrence_append position (suffix := [1]) rfl) test
    | defaultDeclaration =>
      apply Compiles.statement ok (occurrence_append position (suffix := [2]) rfl) _ i
      exact hoist_compiles pass (occurrence_append position (suffix := [2]) rfl) test

end Wrappers

def hoist := Wrappers.hoist function
def declaration := Wrappers.declaration function
def supported := Wrappers.supported function

theorem hoist_compiles (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some x) (test : hoist x = true) : Compiles r opts x :=
  Wrappers.hoist_compiles (check := function) (fun found => leaf ok found) found test

theorem declaration_compiles (ok : Accepted .module (sourceFeatures r opts) src n)
    (found : occurrence n path = some x) (test : declaration x = true) :
    Compiles r opts x :=
  Wrappers.declaration_compiles (check := function) (fun found => leaf ok found) found test

theorem ready (ok : Accepted .module (sourceFeatures r opts) src n)
    (doc : Document n articles) (member : (a,i) ∈ articles.zipIdx)
    (test : supported a.node = true) : Ready r opts i a :=
  Wrappers.ready ok doc member (check := function) (fun found => leaf ok found) test

end Ecma262.Runtime.ModuleCoverage.Functions
