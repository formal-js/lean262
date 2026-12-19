import Checks.PatternAudit
import Ecma262.Runtime.LoopAudit

namespace Checks.LoopAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.LoopAudit Ecma262.Runtime.ReferenceRecords
open Ecma262.Runtime.ScriptSyntax (loopBody)
open Checks.ClassSyntax (MatchNT binding bindingC semi className)
open Checks.ASI (lp rp whileTok forTok falsity)
open Checks.PatternAudit (thisT thisRhs rhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def empty : MatchNT .Statement [semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  prefixRule [semi] leaving rest
  exact .word rfl .done

def falseExpr : MatchNT .Expression [falsity] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 19 prefixRule [falsity] leaving rest
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine Derivation.call (part := [falsity]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl .done
  exact .call (part := input falsity.text) (ts := []) (r := ⟨[],[.chars [102,97,108,115,101]],.always⟩)
    (.tail _ (.head _)) (by simp) (.chars (ps := falsity.text) (ts := []) rfl .done) rfl .done

def pre : Parse {} .WhileStatement [] [whileTok,lp,falsity,rp,semi] := by
  firstRule [whileTok,lp,falsity,rp,semi]
  exact .word rfl (.word rfl (falseExpr (rest := [rp,semi]) (.word rfl (empty (rest := []) .done))))

def letT : Token := {text := [108,101,116]}

def decl : MatchNT .LexicalDeclaration [letT,binding,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [letT,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [letT]) (ts := binding :: semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl ?_
  refine Derivation.call (part := [binding]) (ts := semi :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule [binding] leaving (semi :: rest)
  exact bindingC (rest := semi :: rest) (.skip .done)

def localFor : Parse {} .ForStatement [] [forTok,lp,letT,binding,semi,falsity,semi,thisT,rp,semi] := by
  refine Derivation.call (part := [forTok,lp,letT,binding,semi,falsity,semi,thisT,rp,semi])
    (ts := []) (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  refine .word rfl (.word rfl (decl (rest := [falsity,semi,thisT,rp,semi])
    (.take (falseExpr (rest := [semi,thisT,rp,semi]) (.word rfl (.take ?_))))))
  refine Derivation.call (part := [thisT]) (ts := [rp,semi]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl (empty (rest := []) .done))
  exact thisRhs (rest := [rp,semi]) .done

def falseTest : Evaluation := .done (.value (.boolean false))

variable (r : Realm) {δ : Dispatch} {h final : Heap} {out : Outcome Completion}

theorem pre_translated :
    ScriptSyntax.translateBody r {} {} (root pre) =
      .ok (.body (loopBody (.while (.literal (.boolean false)) .empty) [])) := by rfl

theorem post_translated :
    ScriptSyntax.translateBody r {} {} (root Checks.ASI.doLoop) =
      .ok (.body (loopBody (.doWhile .empty (.literal (.boolean false))) [])) := by rfl

def localInit : ForInit :=
  .lexical false [className] (lexicalDeclaration r false none [.identifier className none])

def localLoop : Labelled := fun labels =>
  forLoop r (localInit r) (some falseTest) (some (rhs.eval r)) emptyStatement labels (some (await r))

/-- The lowered loop, whose denotation is the breakable `localLoop`. -/
def localCode : IR.Labelled :=
  .for (.lexical false [className] (.lexical false none [.identifier className none]))
    (some (.literal (.boolean false))) (some rhs.code) .empty

theorem local_translated :
    ScriptSyntax.translateBody r {} {} (root localFor) =
      .ok (.body (loopBody localCode [])) := by rfl

theorem empty_translated :
    ScriptSyntax.translateBody r {} {} (root Checks.ASI.forLoop) =
      .ok (.body (classic {} (.expression none) none none {code := .empty})) := by rfl

/-- No terminating derivation is possible for for (;;);. -/
theorem no_empty_exit :
    ¬ Runs δ h ((classic {} (.expression none) none none {code := .empty}).run r) final out := by
  have no (v : Value) (answer : Outcome Completion) :
      ¬ Iterations (Runtime.LoopAudit.forStep δ r none none emptyStatement [] []) v h final answer := by
    intro steps
    generalize start : h = initial at steps
    induction steps with
    | finish last | failed last =>
      simp [Runtime.LoopAudit.forStep,bodyStep,emptyStatement,pure,run_done,followed_success,Advances,increment,
        perIteration,again,success] at last
    | more first _ ih =>
      simp [Runtime.LoopAudit.forStep,bodyStep,emptyStatement,pure,run_done,followed_success,Advances,increment,
        perIteration,again,success] at first
      exact ih (start.trans first.1.symm)
  change ¬ run δ ((wrapLabels [] (classic {} (.expression none) none none {code := .empty})).run r)
    h final out
  rw [classic_execution]
  rintro ⟨answer,steps,_⟩
  change forExecution δ r none none emptyStatement [] [] h final answer at steps
  rw [forExecution,perIteration,followed_success] at steps
  exact no _ _ steps

open EnvironmentRecords

/-- For (let C; false; this) ; still allocates a distinct sibling before
the first test. Both bindings become undefined even though neither the
body nor the increment is evaluated. -/
theorem local_execution {ctx : ExecutionContext} {stack : ContextStack} {outer env fresh : EnvId}
    (top : h.contexts = ctx :: stack) (here : ctx.lexical = some outer)
    (vacant : h.envs env = none) (unused : h.envs fresh = none) (diff : fresh ≠ env) :
    ∃ final d copy,
      Runs δ h ((loopBody localCode []).run r) final (.ok (.normal (some .undefined))) ∧
      final.contexts = h.contexts ∧ final.envs env = some (.declarative d) ∧
      final.envs fresh = some (.declarative copy) ∧ d.outer = some outer ∧ copy.outer = some outer ∧
      d.bindings className = some ⟨.mutableBinding false,some .undefined⟩ ∧
      copy.bindings className = d.bindings className := by
  let blank := Declarative.create ctx.lexical
  let allocated := store h env (.declarative blank)
  let cell : Binding := ⟨.mutableBinding false,none⟩
  let waiting := blank.put className (some cell)
  let created := store allocated env (.declarative waiting)
  let inside := {ctx with lexical := some env}
  let active := {created with contexts := inside :: stack}
  let d := waiting.put className (some ⟨.mutableBinding false,some .undefined⟩)
  let initialized := store active env (.declarative d)
  have wait : waiting.bindings className = some ⟨.mutableBinding false,none⟩ :=
    by simp [waiting,Declarative.put,cell]
  have bound : d.bindings className = some ⟨.mutableBinding false,some .undefined⟩ :=
    by simp [d,Declarative.put]
  have lookup : Runs δ active (resolveBinding className false) active
      (.ok ⟨.binding env className,false⟩) := by
    apply resolve_iff.mpr
    refine ⟨inside,env,rfl,rfl,.found (e := .declarative waiting) at_store ?_⟩
    apply EnvironmentRecords.finish_iff.mpr
    exact ⟨rfl,by simp [Declarative.hasBinding,wait]⟩
  have assign : Runs δ active (initializeBinding env className .undefined) initialized (.ok ()) :=
    (Container.initialize_iff (c := .plain) (show active.envs env = some (.declarative waiting) from at_store) True.intro wait).mpr ⟨rfl,rfl⟩
  have declaration : Runs δ active
      (lexicalDeclaration r false none [.identifier className none]) initialized (.ok (.normal none)) := by
    simp only [lexicalDeclaration,bindingEvaluation,List.forIn_cons,Bind.bind,Program.bind_assoc]
    apply Runs.bind_normal lookup
    apply Runs.bind_normal .done
    exact Runs.bind_normal assign .done
  have free : initialized.envs fresh = none := by
    simp only [initialized,active,created,allocated,elsewhere diff,unused]
  have next := fresh_sibling (δ := δ) (h := initialized) (ctx := inside) (rest := stack)
    (d := d) (names := [className]) (values := fun _ => .undefined) rfl rfl at_store
    here free (by simp) (by simp) (by intro n mem; cases List.mem_singleton.mp mem; exact ⟨_,bound⟩)
  let sibling := copied [className] (fun _ => .undefined) (.create (some outer))
  let updated := {store initialized fresh (.declarative sibling) with
    contexts := {inside with lexical := some fresh} :: stack}
  obtain ⟨clone,_,prior,current,_,_,copiedName⟩ := next
  have loop : Runs δ initialized
      (forBody r (some falseTest) (some (rhs.eval r)) emptyStatement [className] []) updated
      (.ok (.normal (some .undefined))) := by
    unfold forBody
    exact Runs.bind_normal clone (.loop (.stop .done) .done)
  have create : Runs δ allocated (createBinding env className (.mutableBinding false))
      created (.ok ()) :=
    (Container.create_iff (c := .plain) (d := blank) at_store True.intro rfl).mpr ⟨rfl,rfl⟩
  have stackRead : Runs δ updated (resourcesOf env) updated (.ok []) := by
    simp only [resourcesOf,Bind.bind,read_at (show updated.envs env = some (.declarative d) from prior)]
    exact .step .resolve .done
  let last := {updated with contexts := ctx :: stack}
  refine ⟨last,d,sibling,?_,top.symm,prior,current,here,rfl,bound,?_⟩
  · change run δ (breakable (localLoop r) []) _ _ _
    simp only [breakable,localLoop,localInit,Bind.bind,run_bind]
    refine .inl ⟨last,.normal (some .undefined),?_,Runs.done⟩
    change Runs δ _ _ _ _
    simp only [forLoop,Bind.bind,context_iff]
    refine ⟨ctx,by rw [top];rfl,?_⟩
    apply Runs.bind_normal (show Runs δ h (newEnv (.declarative blank)) allocated (.ok env)
      from .step (.newEnv vacant) .done)
    have inst : Runs δ allocated (forDeclarationInstantiation env [className] false)
        created (.ok ()) := by
      simp only [forDeclarationInstantiation,List.forIn_cons,Bind.bind,Program.bind_assoc]
      exact Runs.bind_normal create .done
    apply Runs.bind_normal inst
    simp only [scopeWithDisposal,withLexicalEnvironment,Bind.bind,context_iff]
    refine ⟨ctx,by change h.contexts.head? = some ctx; rw [top]; rfl,?_⟩
    apply Runs.bind_normal (BlockExecution.set_lexical (h := created) (i := env) top)
    have through : Runs δ active (do
        let result ← lexicalDeclaration r false none [.identifier className none]
        let .normal _ := result | return result
        forBody r (some falseTest) (some (rhs.eval r)) emptyStatement [className] []) updated
        (.ok (.normal (some .undefined))) := Runs.bind_normal declaration loop
    have cleaned := Runs.bind_normal (BlockExecution.complete (r := r) through)
      (k := fun pending => do disposeResources r (← resourcesOf env) pending (some (await r)))
      (Runs.bind_normal stackRead .done)
    apply Runs.bind_normal cleaned.capture
    exact BlockExecution.finish_lexical (ctx := ctx) (rest := stack) (i := fresh) rfl
  · rw [bound]
    simpa using copiedName className

/-- A matching continue runs the per-iteration copy before the
increment. If GetValue of the increment throws, there is no next test. -/
theorem continue_increment {names labels : List JSString} {label : JSString} {stmt : Statement}
    {inc : Evaluation} {first changed next evaluated : Heap} {ref : Operand} {err : Abrupt}
    {pending : Option Value} (member : label ∈ labels)
    (initial : Runs δ h (createPerIterationEnvironment names) first (.ok ()))
    (ran : Runs δ first stmt changed (.ok (.continueLoop pending (some label))))
    (copy : Runs δ changed (createPerIterationEnvironment names) next (.ok ()))
    (expr : Runs δ next inc evaluated (.ok ref))
    (lookup : Runs δ evaluated (getValue r ref) final (.error err)) :
    Runs δ h (forBody r none (some inc) stmt names labels) final (.error err) := by
  change run δ _ _ _ _
  rw [run_forBody,forExecution,←run_perIteration]
  refine .inl ⟨_,_,initial,.failed ?_⟩
  simp only [Runtime.LoopAudit.forStep,bodyStep]
  refine .inl ⟨_,_,ran,?_⟩
  simp only [Advances,member,ite_true,increment,←run_perIteration (δ := δ)]
  refine .inl ⟨_,_,copy,.inr ⟨_,?_,rfl⟩⟩
  refine .inl ⟨_,_,expr,?_⟩
  rw [←run_value]
  exact lookup

/-- The unmatched continue skips both the environment copy and the
increment, and its empty value is filled with the prior iteration's value. -/
theorem outward_continue {names labels : List JSString} {label : JSString} {stmt : Statement}
    {inc : Evaluation} {prior : Value} (outside : label ∉ labels)
    (ran : Runs δ h stmt final (.ok (.continueLoop none (some label)))) :
    Iterations (Runtime.LoopAudit.forStep δ r none (some inc) stmt names labels) prior h final
      (.ok (.continueLoop (some prior) (some label))) := by
  apply Iterations.finish
  simp only [Runtime.LoopAudit.forStep,bodyStep]
  refine .inl ⟨_,_,ran,?_⟩
  simp only [Advances,outside,ite_false]
  exact ⟨rfl,rfl⟩

theorem post_body_break_skips_test (test : Evaluation) (labels : List JSString) :
    Runs δ h (breakable (doWhileLoop r (breakStatement none) test) labels)
      h (.ok (.normal (some .undefined))) := by
  exact .loop (.stop .done) .done

end Checks.LoopAudit
