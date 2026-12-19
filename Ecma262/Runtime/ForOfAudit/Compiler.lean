module

public import Ecma262.Runtime.ForOfAudit.Async
public import Ecma262.Runtime.ForOfAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (compile accepted pieces wrapLabels labelledResult labelled_execution)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {δ : Dispatch} {r : Realm} {cfg : Config} {opts : Options} {path : List Nat}
  {tail : Bool} {ns : List Node} {ts : Stream} {ρ : Env} {ps : List Piece}
  {mode : Mode} {rhs init : Syntax.Expr} {s : ScriptBody} {name : JSString}

def Mode.kind (r : Realm) : Mode → IterationKind
  | .keys => .enumerate
  | .values => .iterate
  | .asyncValues => asyncKind r

/-- The iteration kind as lowered data. -/
def Mode.iteration : Mode → IR.Iteration
  | .keys => .enumerate
  | .values => .iterate
  | .asyncValues => .asyncIterate

theorem Mode.iteration_denote (r : Realm) (mode : Mode) : mode.iteration.denote r = mode.kind r := by
  cases mode <;> rfl

inductive Lhs where
  | ref (x : Syntax.Expr)
  | assign (p : IR.Pattern)
  | variable (n : JSString)
  | pattern (p : IR.Pattern)
  | declaration (target : IR.ForTarget)

def Lhs.origin : Lhs → Origin
  | .ref _ | .assign _ => .assignment
  | .variable _ | .pattern _ => .variable
  | .declaration _ => .lexical

def Lhs.parts : Lhs → List Piece
  | .ref x => [.expr x]
  | .assign p => [.pattern (.assignment p)]
  | .variable n => [.word [118,97,114],.name n]
  | .pattern p => [.word [118,97,114],.pattern (.binding p)]
  | .declaration target => [.forDecl target]

def Lhs.target (strict : Bool) : Lhs → IR.ForTarget
  | .ref x => .reference x.code (x.target == .webCompat)
  | .assign p => .pattern p
  | .variable n => .binding n strict
  | .pattern p => .pattern p
  | .declaration t => t

def Lhs.vars : Lhs → List IR.VarDecl
  | .variable n => [.binding [n]]
  | .pattern p => [.binding p.names]
  | _ => []

def Lhs.invalid (s : ScriptBody) : Lhs → Bool
  | .ref x => x.target == .invalid
  | .declaration t => t.names.any (s.variables.flatMap IR.VarDecl.names).contains
  | _ => false

def parts (mode : Mode) (lhs : Lhs) (rhs : Syntax.Expr) (s : ScriptBody) : List Piece :=
  .word [102,111,114] :: (mode.opening.map Piece.word ++ lhs.parts ++
    [.word mode.operator,.expr rhs,.word [41],.body s])

def assembled (cfg : Config) (mode : Mode) (lhs : Lhs) (rhs : Syntax.Expr)
    (s : ScriptBody) : ScriptBody :=
  loopBody (.forInOf (lhs.target cfg.strict) rhs.code s.code mode.iteration) (lhs.vars ++ s.variables)

variable {lhs : Lhs}

theorem compile_loop
    (good : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production .ForInOfStatement ts ρ ns) = true)
    (valid : accepted r opts cfg (.production .ForInOfStatement ts ρ ns) = .ok ())
    (children : pieces r opts .ForInOfStatement ns path cfg tail = .ok (.word [102,111,114] :: ps)) :
    compile r opts (.production .ForInOfStatement ts ρ ns) path cfg tail =
      ScriptSyntax.production r cfg opts .ForInOfStatement (.word [102,111,114] :: ps) := by
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [good,valid]; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [children]
  rfl

theorem compile_error
    (invalid : accepted r opts cfg (.production .ForInOfStatement ts ρ ns) = .error .syntaxError) :
    compile r opts (.production .ForInOfStatement ts ρ ns) path cfg tail = .error .syntaxError := by
  unfold accepted at invalid
  cases eq : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production .ForInOfStatement ts ρ ns)
  all_goals
    conv => lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [eq,invalid]
    rfl

theorem compile_standard
    (good : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production .ForInOfStatement ts ρ ns) = true)
    (valid : accepted r opts cfg (.production .ForInOfStatement ts ρ ns) = .ok ())
    (children : pieces r opts .ForInOfStatement ns path cfg tail = .ok (parts mode lhs rhs s)) :
    compile r opts (.production .ForInOfStatement ts ρ ns) path cfg tail =
      if lhs.invalid s then .error .syntaxError else .ok (.body (assembled cfg mode lhs rhs s)) := by
  unfold parts at children
  rw [compile_loop good valid children]
  cases lhs with
  | ref x => rcases x with ⟨_,(_|_|_),_⟩ <;> cases mode <;> rfl
  | _ => cases mode <;> rfl

theorem labelled (labels : List JSString) :
    run δ ((wrapLabels labels (assembled cfg mode lhs rhs s)).run r) =
      labelledResult labels (execution δ r ((lhs.target cfg.strict).denote r) (rhs.eval r) (s.run r)
        (mode.kind r) labels (some (await r))) := by
  funext h final out
  rw [← run_loop]
  have loop : (IR.Labelled.forInOf (lhs.target cfg.strict) rhs.code s.code mode.iteration).denote r =
      breakable (fun labels => forInOf r ((lhs.target cfg.strict).denote r) (rhs.eval r) (s.run r)
        (mode.kind r) labels (some (await r))) := by
    simp only [IR.Labelled.denote,Mode.iteration_denote,IR.Expr.denote_code,ScriptBody.run]
  exact propext (labelled_execution loop labels)

def annexParts (name : JSString) (init rhs : Syntax.Expr) (s : ScriptBody) : List Piece :=
  [.word [102,111,114],.word [40],.word [118,97,114],.name name,.expr init,
   .word [105,110],.expr rhs,.word [41],.body s]

theorem compile_annex
    (good : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (.production .ForInOfStatement ts ρ ns) = true)
    (valid : accepted r opts cfg (.production .ForInOfStatement ts ρ ns) = .ok ())
    (children : pieces r opts .ForInOfStatement ns path cfg tail = .ok (annexParts name init rhs s)) :
    compile r opts (.production .ForInOfStatement ts ρ ns) path cfg tail =
      if cfg.strict || cfg.moduleGoal || !(cfg.annexB || r.browser) then .error .syntaxError
      else .ok (.body (initializedForIn name init rhs s)) := by
  unfold annexParts at children
  rw [compile_loop good valid children]
  rfl

theorem labelled_annex (labels : List JSString) :
    run δ ((wrapLabels labels (initializedForIn name init rhs s)).run r) =
    labelledResult labels (followed (DeclarationAudit.resolve δ name false) fun ref =>
      followed (DeclarationAudit.initial δ r name (init.rhs r)) fun x =>
      followed (put δ r (.ref ref) x) fun _ =>
      execution δ r (forBinding name false) (rhs.eval r) (s.run r) .enumerate labels (some (await r))) := by
  let loop : Labelled := fun labels => do
    let lhs ← resolveBinding name false
    putValue r (.ref lhs) (← (init.rhs r).evaluate r (some name))
    forInOf r (forBinding name false) (rhs.eval r) (s.run r) .enumerate labels (some (await r))
  have eq : run δ (loop labels) = followed (DeclarationAudit.resolve δ name false) fun ref =>
      followed (DeclarationAudit.initial δ r name (init.rhs r)) fun x =>
      followed (put δ r (.ref ref) x) fun _ =>
      execution δ r (forBinding name false) (rhs.eval r) (s.run r) .enumerate labels (some (await r)) := by
    simp only [loop,Bind.bind,run_bind,DeclarationAudit.run_resolve,DeclarationAudit.run_initial,
      run_put,run_loop]
  rw [← eq]
  funext h final out
  exact propext (labelled_execution (inner := loop) rfl labels)

end Ecma262.Runtime.ForOfAudit
