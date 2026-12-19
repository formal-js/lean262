module

public import Ecma262.Runtime.StatementAudit.Hoistable.Compiler

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ScriptSyntax SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node} {path : List Nat}
  {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {name : JSString} {k : NT} {s : Site}

/-- A local obligation on the parameter operands and FunctionBody,
with the shape, binding checks, strictness and label checks available. -/
def Children (r : Realm) (opts : Options) (n : Node) (path : List Nat) (x : Node) : Prop :=
  ∀ d : Form, x = d.node → d.Good → ∀ id, Static (config r (base r) n) d id →
    ∃ program, Inputs r opts (config r (base r) n) path d program

def Ready (r : Realm) (opts : Options) (n y : Node) (s : Site) (k : NT) : Prop :=
  Item y s.tree → s.tree.symbol = some k → Children r opts n s.path s.tree

theorem assembled (ok : Accepted .script (sourceFeatures r opts) src n)
    (shape : ∃ d : Form, x = d.node ∧ d.Good) (bound : boundNames x = .ok names)
    (inheritance : Inherit n path x) (found : AnnexC.occurrence n path.reverse = some x)
    (ready : Children r opts n path x) (tail : Bool) :
    ∃ id, ∃ part : ScriptBody, names = [id] ∧
      LoopAudit.compile r opts x path (config r (base r) n) tail = .ok (.body part) ∧
      part.lexical = [] ∧ (∃ create, part.variables = [.function id create]) ∧
      part.freeBreak = false ∧ part.freeContinue = false ∧ part.usingDecl = false := by
  obtain ⟨d,rfl,good⟩ := shape
  obtain ⟨id,rfl,checked⟩ := static ok found inheritance bound
  obtain ⟨program,inputs⟩ := ready d rfl good id checked
  exact ⟨id,_,rfl,compile good checked inputs tail,d.output_fields _ _ _⟩

/-- The same argument also applies to a named FunctionDeclaration
below an Annex B if arm or a labelled item, at its own source path. -/
theorem compile_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (origin : Origin (base r) (.production .FunctionDeclaration ts ρ xs))
    (off : ρ .Default = false) (bound : boundNames (.production .FunctionDeclaration ts ρ xs) = .ok [name])
    (inheritance : Inherit n path (.production .FunctionDeclaration ts ρ xs))
    (found : AnnexC.occurrence n path.reverse = some (.production .FunctionDeclaration ts ρ xs))
    (ready : Children r opts n path (.production .FunctionDeclaration ts ρ xs)) (tail : Bool) :
    ∃ part : ScriptBody, LoopAudit.compile r opts (.production .FunctionDeclaration ts ρ xs)
      path (config r (base r) n) tail = .ok (.body part) ∧ part.lexical = [] ∧
      (∃ create, part.variables = [.function name create]) ∧ part.freeBreak = false ∧
      part.freeContinue = false ∧ part.usingDecl = false := by
  obtain ⟨id,part,eq,proof⟩ := assembled ok (from_origin origin off (by decide)) bound
    inheritance found ready tail
  cases eq
  exact ⟨part,proof⟩

/-- Direct script declarations have a single var-scoped name, no
lexical names, no free jumps, and no top-level resource declaration.
The body and parameter operands are compiled at their own paths. -/
theorem local_of_ready (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (m : k ∈ kinds) (ready : Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := by
  obtain ⟨_,_,_,leaf⟩ := req.production
  have loc := (located req m leaf).1
  obtain ⟨_,bound⟩ := name_pass ok req m
  obtain ⟨id,part,rfl,compiled,lex,⟨create,vars⟩,flags⟩ :=
    assembled ok (shape req m) bound req.inheritance req.occurrence (ready loc req.tag) s.tail
  rw [leaf] at loc bound
  exact ⟨part,compiled,matched loc m bound part lex (by rw [vars]; rfl),flags⟩

end Ecma262.Runtime.StatementAudit.Hoistable
