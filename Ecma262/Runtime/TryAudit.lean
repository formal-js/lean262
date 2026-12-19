module

public import Ecma262.Runtime.TryAudit.Composition

@[expose] public section

namespace Ecma262.Runtime.TryAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (pieces compile accepted)

variable {δ : Dispatch} {r : Realm} {opts : Options} {cfg source : Config}
    {path : List Nat} {tail : Bool} {ts : Grammar.Stream} {args : List Argument}
    {ps : List Piece} {s : ScriptBody} {p : Option CatchParameter}
    {h final : Heap} {answer : Outcome Completion}

/-- A successful parameterized translation contributes the exact
bound names and initializer. The alternate translation allocates no
additional scope. Early-error failures do not produce a handler. -/
theorem parsed_catch (d : Parse source .Catch args ts)
    (valid : accepted r opts cfg (root d) = .ok ())
    (parts : pieces r opts .Catch (root d).children path cfg tail = .ok ps)
    (typed : Typed ((root d).children.map LoopAudit.slot) ps) :
    ∃ param : Option Parameter, ∃ s locals,
      ps = CatchParts param s locals ∧
      (compile r opts (root d) path cfg tail =
        match param with
        | none => .ok (.handler s none)
        | some x => parameterized opts r x s locals) ∧
      (∀ c p, compile r opts (root d) path cfg tail = .ok (.handler c p) →
        c = s ∧ p = param.map Parameter.binding ∧ distinct (p.map (IR.CatchParam.denote r)) ∧
          ∀ (δ : Dispatch) v, run δ (catchClause (p.map (IR.CatchParam.denote r)) (c.run r) v) =
            catches δ (p.map (IR.CatchParam.denote r)) (s.run r) v) := by
  obtain ⟨flag,shape⟩ := catch_shape d
  rw [shape] at typed
  obtain ⟨param,s,locals,_,rfl⟩ := typed_catch typed
  refine ⟨param,s,locals,rfl,?_⟩
  cases d with
  | call _ _ _ _ done =>
    cases done
    cases param with
    | none =>
      have code := compile_bare valid parts
      refine ⟨code,?_⟩
      intro c p success
      rw [root,code] at success
      cases success
      exact ⟨rfl,rfl,trivial,fun _ _ => rfl⟩
    | some x =>
      have code := compile_catch valid parts
      refine ⟨code,?_⟩
      intro c p success
      rw [root,code,parameterized] at success
      split at success
      · rename_i legal
        cases success
        have nodup : distinct (some (x.binding.denote r)) := by
          change (x.binding.denote r).boundNames.Nodup
          rw [IR.CatchParam.denote_boundNames]
          exact legal.1
        exact ⟨rfl,rfl,nodup,fun _ _ => run_catch (p := some (x.binding.denote r)) nodup _ _⟩
      · contradiction

/-- We quantify over the actual compiled body. Both introduction and
inversion therefore pass through the compiler, at any path and with
either incoming tail-position flag. -/
def compiledRun (δ : Dispatch) (r : Realm) (opts : Options) (tree : Node)
    (path : List Nat) (cfg : Config) (tail : Bool) : Effect Completion :=
  fun h final answer => ∃ s : ScriptBody, compile r opts tree path cfg tail = .ok (.body s) ∧
    Runs δ h (s.run r) final answer

theorem compiled_body {tree : Node}
    (code : compile r opts tree path cfg tail = .ok (.body s)) :
    compiledRun δ r opts tree path cfg tail = run δ (s.run r) := by
  funext h final answer
  apply propext
  constructor
  · rintro ⟨s',eq,proof⟩
    rw [code] at eq
    cases eq
    exact proof
  · exact fun proof => ⟨s,code,proof⟩

theorem parsed_throw (d : Parse source .ThrowStatement args ts)
    (parts : pieces r opts .ThrowStatement (root d).children path cfg tail = .ok ps)
    (typed : Typed ((root d).children.map LoopAudit.slot) ps) :
    sameLine ts.tail ∧ ∃ e : Syntax.Expr,
      ps = [.word [116,104,114,111,119],.expr e,.word [59]] ∧
      compile r opts (root d) path cfg tail = .ok (.body {code := .throw e.code}) ∧
      ∀ δ, compiledRun δ r opts (root d) path cfg tail = thrown δ r (e.eval r) := by
  obtain ⟨line,shape⟩ := throw_shape d
  rw [shape] at typed
  cases typed; rename_i expr; cases expr; rename_i e last
  cases last; rename_i done; cases done
  refine ⟨line,e,rfl,?_⟩
  have code : compile r opts (root d) path cfg tail = .ok (.body {code := .throw e.code}) := by
    cases d; rename_i done; cases done
    exact compile_throw parts
  refine ⟨code,fun δ => ?_⟩
  rw [compiled_body code]
  exact run_throw

/-- All three grammar alternatives. The returned arm determines both
which handler exists and whether there is cleanup. The effect accounts
for BindingInitialization, catch-frame restoration, and the two
different completion channels of Statement. -/
theorem parsed_try (d : Parse source .TryStatement args ts)
    (parts : pieces r opts .TryStatement (root d).children path cfg tail = .ok ps)
    (typed : Typed ((root d).children.map LoopAudit.slot) ps) :
    ∃ a : Arms, ∃ s locals,
      (root d).children.map LoopAudit.slot = a.form.slots ∧ ps = a.parts s locals ∧ a.valid ∧
      compile r opts (root d) path cfg tail = .ok (.body (a.program s)) ∧
      ∀ δ, compiledRun δ r opts (root d) path cfg tail = a.effect δ r s := by
  obtain ⟨form,shape⟩ := try_shape d
  rw [shape] at typed
  obtain ⟨a,s,locals,rfl,valid,rfl⟩ := typed_arms typed
  have code : compile r opts (root d) path cfg tail = .ok (.body (a.program s)) := by
    cases d; rename_i done; cases done
    exact compile_try parts
  refine ⟨a,s,locals,shape,rfl,valid,code,fun δ => ?_⟩
  rw [compiled_body code,run_program valid]

theorem parsed_never_empty (d : Parse source .TryStatement args ts)
    (parts : pieces r opts .TryStatement (root d).children path cfg tail = .ok ps)
    (typed : Typed ((root d).children.map LoopAudit.slot) ps)
    (run : compiledRun δ r opts (root d) path cfg tail h final answer) :
    ∃ c v, answer = .ok c ∧ c.value = some v := by
  obtain ⟨a,s,locals,_,_,_,code,_⟩ := parsed_try d parts typed
  rw [compiled_body code] at run
  change Runs δ h ((a.program s).run r) final answer at run
  rw [Arms.program_run] at run
  exact never_empty (body := s.run r) (handler := a.catcher r) (cleanup := a.finish r) (r := r) run

/-- If the inner evaluations return in their original running frame,
the result of every finite catch execution restores the caller's
lexical environment. Changes to the rest of the heap are retained. -/
theorem live_catch_iff {b : CatchParameter} {body : Statement} {v : Value}
    {ctx : ExecutionContext} {stack : ContextStack}
    (valid : b.boundNames.Nodup) (top : h.contexts = ctx :: stack)
    (live : ∀ i after, h.envs i = none →
      inside δ b body v i (enter h ctx stack i b.boundNames) after answer →
      ∃ now below, after.contexts = now :: below ∧ now.variableEnv = ctx.variableEnv) :
    Runs δ h (catchClause (some b) body v) final answer ↔
      ∃ i after now below, h.envs i = none ∧
        inside δ b body v i (enter h ctx stack i b.boundNames) after answer ∧
        after.contexts = now :: below ∧ now.variableEnv = ctx.variableEnv ∧
        final = {after with contexts := {now with lexical := ctx.lexical} :: below} := by
  constructor
  · intro proof
    obtain ⟨i,after,fresh,run,rfl⟩ := (catch_iff valid top).mp proof
    obtain ⟨now,below,active,same⟩ := live i after fresh run
    exact ⟨i,after,now,below,fresh,run,active,same,LoopAudit.restore_live active same⟩
  · rintro ⟨i,after,now,below,fresh,run,active,same,rfl⟩
    exact restored valid top fresh run active same

/-- BindingInitialization throws before the catch block can execute.
The finalizer runs on the restored heap, with all prior effects, and
may replace that second throw. -/
theorem failed_then_finally {b : CatchParameter} {body block finish : Statement}
    {v thrown : Value} {ctx now : ExecutionContext} {stack below : ContextStack}
    {i : EnvId} {first after : Heap} {c : Completion}
    (valid : b.boundNames.Nodup)
    (raised : record δ r body h first (.ok (.throw v)))
    (top : first.contexts = ctx :: stack) (fresh : first.envs i = none)
    (failure : Runs δ (enter first ctx stack i b.boundNames)
      (b.bindPattern v (some i)) after (.error (.thrown thrown)))
    (active : after.contexts = now :: below) (same : now.variableEnv = ctx.variableEnv)
    (cleanup : record δ r finish
      {after with contexts := {now with lexical := ctx.lexical} :: below} final (.ok c)) :
    Runs δ h (tryStatement r body (some (catchClause (some b) block)) (some finish))
      final (.ok ((select (.throw thrown) c).updateEmpty .undefined)) := by
  apply try_iff.mpr
  refine ⟨_,_,_,.throw thrown,raised,?_,c,cleanup,rfl⟩
  apply record_iff.mpr
  exact .inr (.inl ⟨thrown,binding_failed valid top fresh failure active same,rfl⟩)

/-- HasCallInTailPosition queries the last clause. It never passes
tail position through a handler or finalizer still to execute. -/
theorem tail_paths (kw block c f lp param rp : Node) :
    Tail.child .ThrowStatement [kw,block,rp] 1 = false ∧
    Tail.child .TryStatement [kw,block,c] 1 = false ∧
    Tail.child .TryStatement [kw,block,c] 2 = true ∧
    Tail.child .TryStatement [kw,block,c,f] 1 = false ∧
    Tail.child .TryStatement [kw,block,c,f] 2 = false ∧
    Tail.child .TryStatement [kw,block,c,f] 3 = true ∧
    Tail.child .Catch [kw,lp,param,rp,block] 2 = false ∧
    Tail.child .Catch [kw,lp,param,rp,block] 4 = true ∧
    Tail.child .Catch [kw,block] 1 = true ∧
    Tail.child .Finally [kw,block] 1 = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem var_scope (a : Arms) (s : ScriptBody) :
    (a.program s).lexical = [] ∧
    (a.program s).variables =
      s.variables ++ a.handler.toList.flatMap (fun x => x.1.variables) ++
      a.finalizer.toList.flatMap ScriptBody.variables := by
  cases a <;> simp [Arms.program,Arms.handler,Arms.finalizer,ScriptBody.nested,ScriptBody.list]

end Ecma262.Runtime.TryAudit
