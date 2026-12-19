module

public import Ecma262.Runtime.SourceBounds.Token
public import Ecma262.Runtime.SourceTranslation.Statements

@[expose] public section

namespace Ecma262.Runtime.SourceBounds
open Grammar JSONScript ScriptSyntax SourceTranslation

set_option maxRecDepth 16384
set_option maxHeartbeats 2600000

variable {n : Nat} {r : Realm} {opts : Options} {x : Node} {ts : Grammar.Stream} {ρ : Env}

def one (r : Realm) (n : Nat) :=
  LiteralObjects.arrayLiteral r [.single ((literalCode n).denote r)]

/-- The lowered array literal, which evaluates to the array `one r n`. -/
def arrayCode (n : Nat) : IR.Code := .array [.single (literalCode n)]

theorem arrayCode_denote (r : Realm) (n : Nat) :
    (arrayCode n).denote r = (do return .value (← one r n)) := rfl

theorem array_piece {a : Env} {us : Grammar.Stream}
    (inside : Gives r opts x (.expr {code := literalCode n})) :
    Gives r opts (.production .ArrayLiteral ts ρ [.terminal [left],
      .production .ElementList us a [x],.terminal [right]]) (.expr {code := arrayCode n}) := by
  unfold Gives at *
  simp only [Node.fold,Node.foldChildren,inside]
  rfl

def body (n : Nat) :=
  ScriptBody.list [simple (.expression (arrayCode n))]

theorem body_run (r : Realm) (n : Nat) :
    (body n).run r = Runtime.sequence [expressionStatement r (do return .value (← one r n))] := by
  show Runtime.sequence [expressionStatement r (IR.Code.denote r (arrayCode n))] = _
  rfl

theorem outer {a b c d e f : Env} (inside : Gives r opts x (.expr {code := arrayCode n})) :
    Gives r opts (.production .Script ts a [.production .ScriptBody ts b
      [.production .StatementList ts c [.production .StatementListItem ts d
      [.production .Statement ts e [.production .ExpressionStatement ts f
      [x,.terminal [semi]]]]]]]) (.body (body n)) := by
  unfold Gives at *
  simp only [Node.fold,Node.foldChildren,inside]
  rfl

theorem given (p : Quotation n)
    (decoded : stringUnits (root p) = some (letters n))
    (valid : ∀ s, validString s (root p)) :
    Gives r opts (tree p) (.body (body n)) := by
  have item (env : Env) (tail : Grammar.Stream) :
      Gives r opts ((element p).node env tail) (.expr {code := literalCode n}) := by
    iterate 21 apply layer _ _ (by decide)
    exact literal_piece p decoded valid _
  have expr (env : Env) (tail : Grammar.Stream) :
      Gives r opts ((array p).node env tail) (.expr {code := arrayCode n}) := by
    unfold array Build.expression Build.asArray Build.assignment Build.unary
    iterate 21 apply layer _ _ (by decide)
    simp only [Build.array]
    rw [Complete.forest_mpr (by simp),Complete.forest_mpr (by simp),Complete.forest_mpr (by simp)]
    exact array_piece (item _ _)
  unfold tree
  rw [Build.root_parse]
  apply outer
  exact expr _ _

theorem no_function {t : Node} (h : SourceOnly t) : t.contains .FunctionDeclaration = false := by
  induction h with
  | lift ok children ih =>
    exact parent_free ((SourceOnly.lift ok children).avoids (k := .FunctionDeclaration) rfl) ih

/-- Translation builds a ScriptBody at every length, preserving the
required literal evaluation even at and above the String type bound. -/
theorem translated (p : Quotation n)
    (decoded : stringUnits (root p) = some (letters n))
    (valid : ∀ s, validString s (root p)) (cfg : Config) :
    translatedScript r opts cfg (tree p) = .ok (body n) := by
  have labels (c : Config) : validLabelsFor c (tree p) = true := by
    unfold tree
    rw [Build.root_parse]
    rfl
  have jumps : containsOutsideFunction (tree p) .NewTarget = false ∧
      containsOutsideFunction (tree p) .SuperCall = false ∧
      containsOutsideFunction (tree p) .SuperProperty = false := by
    unfold tree
    rw [Build.root_parse]
    exact ⟨rfl,rfl,rfl⟩
  have cert := certificate p
  have built := given (r := r) (opts := opts) p decoded valid
  unfold Gives at built
  simp only [translatedScript,translateBody,labels,(parsed p).ready,built,jumps.1,jumps.2.1,jumps.2.2,
    cert.source.privateValid,withLegacySites,Node.containsRec_eq,no_function cert.source,ite_true,Bool.not_true,
    Bool.false_eq_true,ite_false,Bind.bind,Except.bind]
  rfl

end Ecma262.Runtime.SourceBounds
