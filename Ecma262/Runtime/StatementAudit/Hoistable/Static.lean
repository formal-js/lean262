module

public import Ecma262.Runtime.StatementAudit.Hoistable.Refinement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ScriptSyntax SourceCode AnnexC StrictMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {d : Form} {n x y : Node} {r : Realm} {opts : Options} {path : List Nat}
  {cfg : Config} {src : Source} {strict : Bool}

def Form.index (d : Form) := (if d.async then 1 else 0) + (if d.generator then 1 else 0) + 1
def Form.bodyPath (d : Form) := (d.index + 5) :: (if d.async || d.generator then [0] else [])
def Form.inner (d : Form) (cfg : Config) := {cfg with strict := hasUseStrictDirective d.body || cfg.strict}

theorem Form.bound (d : Form) : boundNames d.node = boundNames d.name := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl

private theorem paths (d : Form) (outer : Bool) :
    occurrence d.node [d.index] = some d.name ∧
    occurrence d.node d.bodyPath = some d.block ∧
    atPath outer d.node [] = some outer ∧
    atPath outer d.node [d.index] = some (outer || hasUseStrictDirective d.body) ∧
    atPath outer d.node d.bodyPath = some (outer || hasUseStrictDirective d.body) := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
  all_goals
    refine ⟨rfl,rfl,?_,?_,?_⟩ <;> cases outer <;> try rfl
  all_goals simp [Form.node,Form.kind,goal,Form.args,Form.name,Form.body,Form.bodyFrame,
    Form.parameters,Form.bodyPath,Form.index,Form.block,ParameterAudit.Frame.node,
    GeneratorDefinitionAudit.Kind.goal,GeneratorDefinitionAudit.Kind.body,atPath,mode,Node.children,
    childStrict,pendingArrow,entersStrictFunction,Node.symbol,functionCode,Contains.ordinaryOrGenerator,isBody]
  all_goals apply Bool.eq_iff_iff.mpr; simp

private theorem occurrence_append (found : occurrence n path = some x)
    (more : occurrence x suffix = some y) : occurrence n (path ++ suffix) = some y := by
  induction path generalizing n with
  | nil => cases found; exact more
  | cons i rest ih =>
    cases e : n.children[i]? <;> simp [occurrence,e] at found ⊢
    exact ih found

private theorem outside (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path = some x)
    (query : atPath (scriptIsStrict n) n path = some strict) :
    let cfg := {config r (base r) n with strict}
    (match x.symbol with
    | some .FunctionBody => checkScope x
    | some .ClassTail => unless validClassTail x do throw .syntaxError
    | _ => checkFunction cfg x : ModuleResult Unit) = .ok () := by
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have here := checked_at checked.2.2 found query
  simp [config,base,Entry.config,sourceFeatures,Entry.goal] at here ⊢
  exact here

private theorem labels (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path = some x) (tag : x.symbol = some .FunctionBody)
    (query : atPath (scriptIsStrict n) n path = some strict) :
    validLabelsFor {config r (base r) n with strict} x = true := by
  have all := ok.errors
  unfold check checkMode at all
  have checked := ((sequence_ok _ _).mp all).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have statements := checked.2.1
  unfold validStatements at statements
  simp only [stable,complete,ite_true] at statements
  have checks := checked_at (strict := strict) statements found
  have inherit : (Entry.script.origin.initial n || (Entry.script.config (sourceFeatures r opts)).moduleGoal ||
      hasUseStrictDirective n) = scriptIsStrict n := by
    simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
  rw [inherit] at checks
  have here := ((sequence_ok _ _).mp (checks query)).2
  rw [tag] at here
  simp only [config,base,Entry.config,sourceFeatures,Entry.goal,Bool.or_self] at here ⊢
  change (if validLabelsFor {annexB := r.browser,strict} x then .ok () else
    if StatementErrors.oversizedLabel x then .error .stringLimit else .error .syntaxError : ModuleResult Unit) = .ok () at here
  split at here
  · assumption
  · split at here <;> contradiction

theorem body_scope (d : Form) : checkScope d.body = checkScope d.block := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl

theorem body_labels (d : Form) (cfg : Config) :
    validLabelsFor cfg d.body = validLabelsFor cfg d.block := by
  have eq (q : Labels.Check) : Labels.inspect q d.body {} = Labels.inspect q d.block {} := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | rfl | exact Bool.or_false _
  simp only [validLabelsFor,validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,eq]

structure Static (cfg : Config) (d : Form) (name : JSString) : Prop where
  bound : boundNames d.node = .ok [name]
  decode : identifierStringValue d.name = some name
  valid : validIdentifier (d.inner cfg).strict cfg.moduleGoal d.name = true
  checked : checkFunction cfg d.node = .ok ()
  scope : checkScope d.body = .ok ()
  labels : validLabelsFor (d.inner cfg) d.body = true

theorem static (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path.reverse = some d.node)
    (inheritance : Inherit n path d.node) (bound : boundNames d.node = .ok names) :
    ∃ id, names = [id] ∧ Static (config r (base r) n) d id := by
  obtain ⟨idAt,bodyAt,outer,modeId,modeBody⟩ := paths d (scriptIsStrict n)
  have seenId := occurrence_append found idAt
  have seenBody := occurrence_append found bodyAt
  rw [←inheritance] at outer modeId modeBody
  rw [List.append_nil] at outer
  have nameOk := (local_checked ok seenId modeId).1
  have funOk := outside ok found outer
  have scopeOk := outside ok seenBody modeBody
  have labelOk := labels ok seenBody rfl modeBody
  have nameBound := d.bound.symm.trans bound
  obtain ⟨id,rfl,decode⟩ := id_same ok.parsed seenId rfl nameBound
  refine ⟨id,rfl,bound,decode,?_,?_,?_,?_⟩
  · change (if validIdentifier (false || (scriptIsStrict n || hasUseStrictDirective d.body))
        false d.name then .ok () else .error .syntaxError : ModuleResult Unit) = .ok () at nameOk
    rw [Bool.false_or,Bool.or_comm] at nameOk
    split at nameOk
    · assumption
    · contradiction
  · rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> exact funOk
  · rw [body_scope]; exact scopeOk
  · rw [body_labels,Form.inner,Bool.or_comm]; exact labelOk

end Ecma262.Runtime.StatementAudit.Hoistable
