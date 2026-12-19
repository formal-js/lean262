module

public import Ecma262.Runtime.TryAudit.Grammar
public import Ecma262.Runtime.TryAudit.Effects
public import Ecma262.Runtime.LoopAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.TryAudit
open Grammar ScriptSyntax
open LoopAudit (pieces compile accepted Slot slot)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

inductive Parameter where
  | name (n : JSString)
  | pattern (p : IR.Pattern)

def Parameter.piece : Parameter → Piece
  | .name n => .name n
  | .pattern p => .pattern (.binding p)

def Parameter.binding : Parameter → IR.CatchParam
  | .name n => .binding n
  | .pattern p => .pattern p.names p

/-- The denoted CatchParameter: for a name, the binding of `identifier`. -/
theorem Parameter.binding_denote (r : Realm) (p : Parameter) :
    p.binding.denote r = match p with
      | .name n => identifier n
      | .pattern b => ⟨b.names,b.denote r⟩ := by
  cases p <;> rfl

def Parameter.simple : Parameter → Bool
  | .name _ => true
  | .pattern _ => false

/-- The Annex B relaxation for var names depends on the production
used to bind the exception, not the cardinality of BoundNames. -/
def allowed (legacy simple : Bool) (names locals vars : List JSString) : Prop :=
  names.Nodup ∧ (∀ n ∈ names, n ∉ locals) ∧
    ((legacy && simple) = true ∨ ∀ n ∈ names, n ∉ vars)

instance (legacy simple : Bool) (names locals vars : List JSString) :
    Decidable (allowed legacy simple names locals vars) := by
  unfold allowed
  infer_instance

def parameterized (opts : Options) (r : Realm) (p : Parameter) (s : ScriptBody)
    (locals : List JSString) : Syntax.Translation Piece :=
  if allowed (r.browser || opts.legacyCatchVar) p.simple p.binding.names locals
      (s.variables.flatMap IR.VarDecl.names)
  then .ok (.handler s (some p.binding))
  else .error .syntaxError

def CatchParts (p : Option Parameter) (s : ScriptBody) (locals : List JSString) : List Piece :=
  match p with
  | none => [.word [99,97,116,99,104],.block s locals]
  | some p => [.word [99,97,116,99,104],.word [40],p.piece,.word [41],.block s locals]

inductive Arms where
  | caught (c : ScriptBody) (p : Option IR.CatchParam)
  | cleanup (f : ScriptBody)
  | both (c : ScriptBody) (p : Option IR.CatchParam) (f : ScriptBody)

def Arms.form : Arms → Form
  | .caught .. => .caught
  | .cleanup .. => .cleanup
  | .both .. => .both

def Arms.parts (body : ScriptBody) (locals : List JSString) : Arms → List Piece
  | .caught c p => [.word [116,114,121],.block body locals,.handler c p]
  | .cleanup f => [.word [116,114,121],.block body locals,.cleanup f]
  | .both c p f => [.word [116,114,121],.block body locals,.handler c p,.cleanup f]

def Arms.handler : Arms → Option (ScriptBody × Option IR.CatchParam)
  | .caught c p | .both c p _ => some (c,p)
  | .cleanup _ => none

def Arms.finalizer : Arms → Option ScriptBody
  | .caught .. => none
  | .cleanup f | .both _ _ f => some f

def Arms.catcher (a : Arms) (r : Realm) : Option (Value → Statement) :=
  a.handler.map fun (c,p) => catchClause (p.map (IR.CatchParam.denote r)) (c.run r)

def Arms.finish (a : Arms) (r : Realm) : Option Statement := a.finalizer.map (·.run r)

def Arms.program (a : Arms) (body : ScriptBody) : ScriptBody :=
  let statements := [body] ++ a.handler.toList.map Prod.fst ++ a.finalizer.toList
  (ScriptBody.list statements).nested
    (.try body.code (a.handler.map fun (c,p) => ⟨p,c.code⟩) (a.finalizer.map ScriptBody.code))

theorem Arms.program_run (a : Arms) (r : Realm) (body : ScriptBody) :
    (a.program body).run r = tryStatement r (body.run r) (a.catcher r) (a.finish r) := by
  rcases a with ⟨_,_ | _⟩ | _ | ⟨_,_ | _,_⟩ <;> rfl

variable {r : Realm} {opts : Options} {cfg source : Config} {path : List Nat} {tail : Bool}
    {ns : List Node} {ts : Grammar.Stream} {ρ : Env} {nt : NT} {args : List Argument}
    {kw : List Nat} {ps : List Piece} {p : Parameter} {locals : List JSString} {s : ScriptBody}
    {arm : Arms} {e : Syntax.Expr}

theorem compile_keyword (kind : nt = .ThrowStatement ∨ nt = .TryStatement ∨
    nt = .Catch ∨ nt = .Finally)
    (valid : accepted r opts cfg (.production nt ts ρ ns) = .ok ())
    (parts : pieces r opts nt ns path cfg tail = .ok (.word kw :: ps)) :
    compile r opts (.production nt ts ρ ns) path cfg tail =
      ScriptSyntax.production r cfg opts nt (.word kw :: ps) := by
  unfold accepted at valid
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces r opts _ ns path cfg tail
      rw [parts]
    rfl

theorem compile_parameter
    (parts : pieces r opts .CatchParameter ns path cfg tail = .ok [p.piece]) :
    compile r opts (.production .CatchParameter ts ρ ns) path cfg tail = .ok p.piece := by
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [parts]
  cases p <;> rfl

theorem compile_throw
    (parts : pieces r opts .ThrowStatement ns path cfg tail =
      .ok [.word [116,104,114,111,119],.expr e,.word [59]]) :
    compile r opts (.production .ThrowStatement ts ρ ns) path cfg tail =
      .ok (.body {code := .throw e.code}) := by
  rw [compile_keyword (.inl rfl) (ts := ts) (ρ := ρ) rfl parts]
  rfl

theorem compile_try
    (parts : pieces r opts .TryStatement ns path cfg tail = .ok (arm.parts s locals)) :
    compile r opts (.production .TryStatement ts ρ ns) path cfg tail =
      .ok (.body (arm.program s)) := by
  cases arm <;> unfold Arms.parts at parts <;>
    rw [compile_keyword (.inr (.inl rfl)) (ts := ts) (ρ := ρ) rfl parts] <;> rfl

theorem compile_finally
    (parts : pieces r opts .Finally ns path cfg tail =
      .ok [.word [102,105,110,97,108,108,121],.block s locals]) :
    compile r opts (.production .Finally ts ρ ns) path cfg tail = .ok (.cleanup s) := by
  rw [compile_keyword (.inr (.inr (.inr rfl))) (ts := ts) (ρ := ρ) rfl parts]
  rfl

theorem compile_catch_error
    (bad : accepted r opts cfg (.production .Catch ts ρ ns) = .error .syntaxError) :
    compile r opts (.production .Catch ts ρ ns) path cfg tail = .error .syntaxError := by
  unfold accepted at bad
  conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [bad]
  rfl

theorem compile_bare
    (valid : accepted r opts cfg (.production .Catch ts ρ ns) = .ok ())
    (parts : pieces r opts .Catch ns path cfg tail = .ok (CatchParts none s locals)) :
    compile r opts (.production .Catch ts ρ ns) path cfg tail = .ok (.handler s none) := by
  unfold CatchParts at parts
  rw [compile_keyword (.inr (.inr (.inl rfl))) valid parts]
  rfl

theorem compile_catch
    (valid : accepted r opts cfg (.production .Catch ts ρ ns) = .ok ())
    (parts : pieces r opts .Catch ns path cfg tail = .ok (CatchParts (some p) s locals)) :
    compile r opts (.production .Catch ts ρ ns) path cfg tail = parameterized opts r p s locals := by
  unfold CatchParts at parts
  rw [compile_keyword (.inr (.inr (.inl rfl))) valid parts]
  cases p with
  | name n =>
    change ScriptSyntax.handler r opts n s locals = _
    by_cases lexical : n ∈ locals
    · simp [ScriptSyntax.handler,parameterized,allowed,Parameter.binding,IR.CatchParam.names,lexical]
      rfl
    · cases legacy : r.browser || opts.legacyCatchVar <;>
        by_cases conflict : n ∈ s.variables.flatMap IR.VarDecl.names <;>
        simp [ScriptSyntax.handler,parameterized,allowed,Parameter.simple,Parameter.binding,
          IR.CatchParam.names,lexical,legacy,conflict,-List.mem_flatMap] <;> rfl
  | pattern pat =>
    have cond : (pat.names.Nodup ∧ ¬pat.names.any
        (locals ++ s.variables.flatMap IR.VarDecl.names).contains) ↔
        allowed (r.browser || opts.legacyCatchVar) false pat.names locals
          (s.variables.flatMap IR.VarDecl.names) := by
      simp [allowed]
      grind
    simp only [ScriptSyntax.production,StmtKind.of,catchProduction,Parameter.piece,parameterized,Parameter.simple,
      Parameter.binding,IR.CatchParam.names,cond]
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> rfl

end Ecma262.Runtime.TryAudit
