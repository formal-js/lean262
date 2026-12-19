module

public import Ecma262.Grammar.EvalEarlyAudit
public import Ecma262.Runtime.EvalEarlyAuditLocation
public import Ecma262.Runtime.EvalCoverage.Perform
public import Ecma262.Runtime.ClassEarlyAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.EvalEarlyAudit
open Grammar SourceCode Grammar.EvalEarlyAudit DynamicAudit
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {δ : Dispatch} {h mid permitted final : Heap} {loc : EvalLocation}
  {r : Realm} {opts : ScriptSyntax.Options} {direct strict : Bool}
  {features : Features} {src : Source} {tree : Node} {d : Option EvalContext}
  {v : Value} {text : JSString} {ts us : Grammar.Stream} {ρ σ : Env}
  {xs : List Node}

/-- On the generated Script wrapper the additional eval queries cross
the singleton edge to ScriptBody unchanged. -/
theorem wrapper :
    Permitted d (script ts ρ us σ xs) ↔ Permitted d (body us σ xs) := by
  have call : containsNonterminal (script ts ρ us σ xs) .SuperCall =
      containsNonterminal (body us σ xs) .SuperCall := Bool.or_false _
  have property : containsNonterminal (script ts ρ us σ xs) .SuperProperty =
      containsNonterminal (body us σ xs) .SuperProperty := Bool.or_false _
  have args : containsArguments (script ts ρ us σ xs) =
      containsArguments (body us σ xs) := Bool.or_false _
  have w := SuperAudit.script_wrapper (ts := ts) (us := us) (ρ := ρ) (σ := σ) (xs := xs) []
  unfold Permitted Allowed
  rw [call,property,args]
  unfold script body
  rw [w.1,w.2.1,w.2.2]

theorem permitted_source (ok : Accepted (.eval d) features src tree) :
    Permitted d tree := by
  cases StatementAudit.source ok.parsed with
  | empty =>
    have none : ∀ {p : Prop}, false = true → p := fun bad => (Bool.false_ne_true bad).elim
    exact ⟨⟨none,none,none,none⟩,fun _ => ⟨rfl,rfl⟩⟩
  | body => exact wrapper.mpr (accepted.mp ok).2.2.2

/-- Context transfer does not reparse the input when inherited
strictness is unchanged. The four checks are necessary and sufficient
for eval in the new direct-call environment, for every nested subtree. -/
theorem direct_iff {old fresh : EvalContext}
    (ok : Accepted (.eval (some old)) features src tree)
    (same : fresh.callerStrict = old.callerStrict) :
    Accepted (.eval (some fresh)) features src tree ↔ Allowed fresh tree := by
  constructor
  · exact fun h => (permitted_source h).1
  · intro good
    cases old with
    | mk =>
      cases fresh with
      | mk =>
        cases same
        cases StatementAudit.source ok.parsed with
        | empty => exact ⟨ok.parsed,ok.errors,ok.patterns⟩
        | body =>
          obtain ⟨p,v,prior,_⟩ := accepted.mp ok
          exact accepted.mpr ⟨p,v,prior,wrapper.mp ⟨good,fun h => by cases h⟩⟩

/-- Nested functions, arrows and computed names are handled by the
actual Contains SDOs. The redundant contextual tests in indirect eval
cannot reject any accepted Script. -/
theorem indirect_iff :
    Accepted (.eval none) features src tree ↔ Accepted .script features src tree := by
  constructor
  · intro ok
    refine ⟨ok.parsed,?_,ok.patterns⟩
    cases StatementAudit.source ok.parsed with
    | empty => exact ok.errors
    | body =>
      obtain ⟨_,_,⟨prior,scope⟩,a,no⟩ := accepted.mp ok
      obtain ⟨noSuper,priv⟩ := no rfl
      have noNew := Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (a.1 h))
      refine (AnnexC.sequence_ok _ _).mpr ⟨prior,?_⟩
      unfold body at scope noSuper priv noNew
      simp only [checkTopLevel,Bind.bind,Except.bind,scope,noSuper,priv,noNew]
      rfl
  · intro ok
    obtain ⟨call,prop,newT,priv⟩ := SuperAudit.script ok
    cases StatementAudit.source ok.parsed with
    | empty => exact ⟨ok.parsed,ok.errors,ok.patterns⟩
    | @body x ts ρ us σ _ =>
      have checks := (AnnexC.sequence_ok _ _).mp ok.errors
      have top := checks.2
      simp only [checkTopLevel,AnnexC.sequence_ok] at top
      refine accepted.mpr ⟨ok.parsed,ok.patterns,⟨checks.1,top.1⟩,(wrapper (ts := ts) (ρ := ρ)).mp ?_⟩
      unfold Permitted Allowed
      simp only [script,body,call,prop,newT,priv]
      have clean := top.2
      split at clean
      · cases clean
      · rename_i test
        have absent := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
          (Bool.eq_false_iff.mpr test)).1).1
        rw [(SuperAudit.script_wrapper []).1,absent]
        simp

/-- The effective caller context. A non-direct invocation has no inherited
flags, independent of the lexical scope of its caller. -/
def inherited (direct strict : Bool) (loc : EvalLocation) : Option EvalContext :=
  if direct then some ⟨strict,loc.inFunction,loc.inMethod,loc.derived,loc.field⟩ else none

/-- Conditions on the parse which do not assume the very checks under
audit. In particular, the parameterized context tests are absent here. -/
structure Prepared (d : Option EvalContext) (features : Features)
    (src : Source) (tree : Node) : Prop where
  parsed : ASI.RefinedText ((Entry.eval d).config features) .Script [] src tree
  valid : ValidExpressions { (Entry.eval d).config features with
    strict := (Entry.eval d).origin.initial tree } features.callTargets false tree
  earlier : checkTreeMode { (Entry.eval d).config features with
    strict := (Entry.eval d).origin.initial tree } features tree false = .ok ()
  scope : ∀ b ∈ tree.children, checkScope b = .ok ()

theorem Prepared.accepted_iff (p : Prepared d features src tree) :
    Accepted (.eval d) features src tree ↔ Permitted d tree := by
  refine ⟨permitted_source,fun good => ?_⟩
  cases StatementAudit.source p.parsed with
  | empty =>
    exact ⟨p.parsed,(AnnexC.sequence_ok _ _).mpr ⟨p.earlier,rfl⟩,p.valid⟩
  | body =>
    exact accepted.mpr ⟨p.parsed,p.valid,⟨p.earlier,p.scope _ (.head _)⟩,wrapper.mp good⟩

theorem Prepared.rejected (p : Prepared d features src tree) (bad : ¬ Permitted d tree) :
    tree.children.isEmpty = false ∧ check (.eval d) features tree = .error .syntaxError := by
  cases StatementAudit.source p.parsed with
  | empty =>
    exact False.elim (bad (permitted_source ⟨p.parsed,
      (AnnexC.sequence_ok _ _).mpr ⟨p.earlier,rfl⟩,p.valid⟩))
  | body => exact ⟨rfl,reject ⟨p.earlier,p.scope _ (.head _)⟩ (mt wrapper.mpr bad)⟩

/-- A context violation raises the actual SyntaxError before allocation of
the eval context. The heap after the host hook, including all effects it
may have had on the environment chain, is the one used for the check. -/
theorem perform_reject
    (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (allowed : Runs δ mid (δ.host.ensureCompile (evalRequest r v text direct)) permitted (.ok ()))
    (whereThis : Location permitted direct loc)
    (p : Prepared (inherited direct strict loc) (sourceFeatures r opts)
      (UTF16.stringToCodePoints text) tree)
    (bad : ¬ Permitted (inherited direct strict loc) tree) :
    Runs δ h (performEval r v (direct && strict) direct opts) permitted
      (.error (.fault .syntaxError)) := by
  apply eval_steps (tree := tree) obtained allowed
    (location.mpr ⟨loc,rfl,rfl,whereThis⟩)
  · have run := parse_success (δ := δ) (h := permitted) p.parsed p.valid rfl
    cases direct <;> exact run
  · obtain ⟨ne,err⟩ := p.rejected bad
    have same : evalEntry direct (direct && strict) loc = .eval (inherited direct strict loc) := by
      cases direct <;> rfl
    rw [eval_source_error ne (same ▸ err)]
    exact .done

/-- When the tests pass, the same preparation hypotheses suffice to reach
the real evaluator, with a compiler result derived from the refined parse.
Both normal and abrupt execution of the continuation are admitted. -/
theorem perform_permitted
    (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (allowed : Runs δ mid (δ.host.ensureCompile (evalRequest r v text direct)) permitted (.ok ()))
    (whereThis : Location permitted direct loc)
    (p : Prepared (inherited direct strict loc) (sourceFeatures r opts)
      (UTF16.stringToCodePoints text) tree)
    (good : Permitted (inherited direct strict loc) tree) :
    if tree.children.isEmpty then
      Runs δ h (performEval r v (direct && strict) direct opts) permitted (.ok .undefined)
    else ∃ code, ∀ h' result, Runs δ permitted
      (evalScript r tree code ((direct && strict) || scriptIsStrict tree) direct opts.legacyCatchVar)
      h' result → Runs δ h (performEval r v (direct && strict) direct opts) h' result :=
  EvalCoverage.perform obtained allowed (location.mpr ⟨loc,rfl,rfl,whereThis⟩)
    (p.accepted_iff.mpr good)

/-- The draft appends a description only the first time it is seen in
the scan from the innermost private environment outwards. -/
def collect (seen : List JSString) : List JSString → List JSString
  | [] => seen
  | x :: xs => collect (if x ∈ seen then seen else seen ++ [x]) xs

theorem collect_mem (s : JSString) (seen xs : List JSString) :
    s ∈ collect seen xs ↔ s ∈ seen ∨ s ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect,ih]
    split <;> simp <;> grind

theorem distinct (xs : List JSString) : (collect [] xs).Nodup := by
  suffices ∀ seen : List JSString, seen.Nodup → (collect seen xs).Nodup from this [] .nil
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro seen ok
    rw [collect]
    apply ih
    split
    · exact ok
    · rename_i fresh
      apply List.nodup_append.mpr
      refine ⟨ok,by simp,?_⟩
      intro a member b singleton eq
      have same := List.mem_singleton.mp singleton
      exact fresh (same ▸ eq ▸ member)

/-- The implementation's undeduplicated list, on the Script wrapper,
agrees with the draft's duplicate-suppressing scan on the actual body.
Shadowing outer private names and nested class scopes are unrestricted. -/
theorem private_scan (env : Option PrivateEnv) :
    privateIdentifiersValid (script ts ρ us σ xs) env =
      allPrivateIdentifiersValid (body us σ xs)
        (collect [] (privateDescriptions (env.getD .root))) := by
  unfold privateIdentifiersValid script body
  rw [(SuperAudit.script_wrapper _).2.2]
  apply Bool.eq_iff_iff.mpr
  simp [Grammar.ClassEarlyAudit.scope_iff,Grammar.ClassEarlyAudit.Bound,collect_mem]

/-- Heap on entry to a strict direct eval, omitting the pushed context.
An early source error never incurs either of these allocations. -/
def provision (h : Heap) (caller : ExecutionContext) (id : EnvId) (tree : Node) : Heap :=
  let allocated := EnvironmentRecords.store h id (.declarative (.create caller.lexical))
  if tree.contains .TemplateLiteral then
    {allocated with dynamicRootCount := h.dynamicRootCount + 1}
  else allocated

variable {caller : ExecutionContext} {stack : ContextStack} {o : ObjectId} {id : EnvId}

/-- A private name still unbound during instantiation in strict direct
eval becomes a thrown SyntaxError object in the eval realm. No user code
or conflict check executes before throwing. The stack is restored even
if the script contained a template literal. -/
theorem private_failure (top : h.contexts = caller :: stack)
    (fresh : h.envs id = none) (available : h.objects o = none)
    (missing : privateIdentifiersValid tree caller.privateEnv = false)
    (code : BodyCode) (legacyCatch : Bool) :
    Runs δ h (evalScript r tree code true true legacyCatch)
      ((provision h caller id tree).set o (errorCell (r.errorProto (.native .syntaxError))))
      (.error (.thrown (.object o))) := by
  let start := provision h caller id tree
  let root := if tree.contains .TemplateLiteral then 2 * h.dynamicRootCount + 1 else 0
  let frame : ExecutionContext :=
    {realm := r,origin := caller.origin,lexical := some id,variableEnv := some id,
     privateEnv := caller.privateEnv,templateRoot := root}
  let entry := {start with contexts := frame :: h.contexts}
  have can : entry.objects o = none := by
    cases flag : tree.contains .TemplateLiteral <;>
      simp [entry,start,provision,flag,EnvironmentRecords.store,available]
  have blocked := mt (Runtime.ClassEarlyAudit.eval_iff tree caller.privateEnv).mpr
    (show ¬ privateIdentifiersValid tree caller.privateEnv = true by rw [missing]; decide)
  have run : Runs δ entry (frameBody r tree code frame id id true legacyCatch)
      (entry.set o (errorCell (r.errorProto (.native .syntaxError))))
      (.error (.thrown (.object o))) := by
    unfold frameBody
    apply Runs.expose_fault _ _ can
    rw [Runtime.ClassEarlyAudit.eval_unbound (outer := frame.privateEnv) blocked]
    exact .done
  have back := eval_frame (r := r) (tree := tree) (strict := true) (direct := true)
    top id fresh id (by intro _ x; contradiction) code legacyCatch run
  cases flag : tree.contains .TemplateLiteral <;>
    simpa only [entry,start,provision,flag,ite_true,ite_false,Bool.false_eq_true,
      EnvironmentRecords.store,Heap.set] using back

/-- Whole PerformEval consequence. The strictness can be inherited or
introduced by a directive. The script is accepted, and the missing
private name is tested only in its newly created eval frame. -/
theorem perform_private_failure
    (obtained : Runs δ h (codeForEval v) mid (.ok (some text)))
    (allowed : Runs δ mid (δ.host.ensureCompile (evalRequest r v text true)) permitted (.ok ()))
    (whereThis : Location permitted true loc)
    (ok : Accepted (evalEntry true strict loc) (sourceFeatures r opts)
      (UTF16.stringToCodePoints text) tree)
    (mode : (strict || scriptIsStrict tree) = true)
    (top : permitted.contexts = caller :: stack)
    (fresh : permitted.envs id = none) (available : permitted.objects o = none)
    (missing : privateIdentifiersValid tree caller.privateEnv = false) :
    Runs δ h (performEval r v strict true opts)
      ((provision permitted caller id tree).set o (errorCell (r.errorProto (.native .syntaxError))))
      (.error (.thrown (.object o))) := by
  have ne : tree.children.isEmpty = false := by
    cases StatementAudit.source ok.parsed with
    | empty => cases missing
    | body => rfl
  have reached := EvalCoverage.perform obtained allowed
    (location.mpr ⟨loc,rfl,rfl,whereThis⟩) ok
  simp only [ne,Bool.false_eq_true,ite_false,Bool.true_and,mode] at reached
  obtain ⟨code,run⟩ := reached
  exact run _ _ (private_failure top fresh available missing code _)

/-- In indirect eval no failure of this particular private-name check
can occur between the Script early errors and instantiation. -/
theorem indirect_private (ok : Accepted (.eval none) features src tree) :
    privateIdentifiersValid tree none = true :=
  (SuperAudit.script (indirect_iff.mp ok)).2.2.2

/-- Inversion at an actual function record. A lexical function can only
be an intermediate link in CurrentThis. An uninitialized (nonlexical)
this is a valid stopping point, as required before a first super call.
ContainsArguments follows syntactic edges including computed names. -/
theorem function_iff {f : FunctionEnv} {j : EnvId} {c : Cell} {slots : FunctionSlots}
    (located : Runs δ h (evalLocation true) final (.ok loc))
    (whereThis : EnvironmentRecords.CurrentThis h j (.function f))
    (found : h.objects f.functionObject = some c) (code : c.flavor = .function slots)
    (p : Prepared (inherited true strict loc) features src tree) :
    Accepted (evalEntry true strict loc) features src tree ↔
      (containsNonterminal tree .SuperProperty = true → ∃ obj, c.homeObject = some obj) ∧
      (containsNonterminal tree .SuperCall = true → c.constructorKind = .derived) ∧
      (Grammar.ClassEarlyAudit.Ref tree → slots.fieldInitializerName = none) := by
  obtain ⟨l,_,same,path⟩ := location.mp located
  cases same
  have eq := unique path (.function whereThis found code)
  rw [(binding (δ := δ) whereThis found).1] at eq
  refine p.accepted_iff.trans ?_
  rw [eq]
  simp [Permitted,Allowed,inherited,Grammar.ClassEarlyAudit.arguments_iff,
    Option.isSome_iff_exists]

end Ecma262.Runtime.EvalEarlyAudit
