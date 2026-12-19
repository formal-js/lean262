module

public import Ecma262.Runtime.StatementAudit.Hoistable

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ScriptSyntax SourceCode AnnexC StrictMode LegacyAudit ParameterAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {cfg : Config} {src : Source} {n x y : Node}
    {nt : NT} {f : Frame} {d : Form} {strict : Bool} {path : List Nat} {name : JSString}

def Seen (n x : Node) (strict : Bool) :=
  ∃ address, occurrence n address = some x ∧
    ∀ suffix, atPath (scriptIsStrict n) n (address ++ suffix) = atPath strict x suffix

theorem Seen.descend (seen : Seen n x strict)
    (slot : x.children[i]? = some y)
    (step : ∀ rest, atPath strict x (i::rest) = atPath strict y rest) : Seen n y strict := by
  obtain ⟨address,found,eq⟩ := seen
  refine ⟨_,occurrence_child found slot,fun rest => ?_⟩
  rw [List.append_assoc,eq]
  exact step rest

private theorem at_params (d : Form) (outer : Bool) (rest : List Nat) :
    atPath outer d.node ((d.index+2)::rest) =
      atPath (outer || hasUseStrictDirective d.body) d.parameters rest := by
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> cases outer <;> try rfl
  all_goals
    simp only [Form.node,Form.args,Form.parameters,Form.index,ite_true,Bool.false_eq_true,ite_false,
      List.cons_append,List.nil_append,atPath,Node.children,List.getElem?_cons_succ,
      List.getElem?_cons_zero,Bind.bind,Option.bind]
    congr 1
    all_goals apply Bool.eq_iff_iff.mpr; simp [mode,Form.kind,goal,Form.body,Form.bodyFrame,
      Form.name,Frame.node,GeneratorDefinitionAudit.Kind.goal,GeneratorDefinitionAudit.Kind.body,
      Node.symbol,childStrict,entersStrictFunction,Node.children,functionCode,
      Contains.ordinaryOrGenerator,isBody]

private theorem seen_params (found : occurrence n path.reverse = some d.node)
    (inheritance : Inherit n path d.node) :
    Seen n d.parameters (d.inner (config r (base r) n)).strict := by
  have slot : d.node.children[d.index+2]? = some d.parameters := by
    rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl
  refine ⟨_,occurrence_child found slot,fun rest => ?_⟩
  rw [List.append_assoc,inheritance]
  refine (at_params _ _ _).trans ?_
  congr 1
  exact Bool.or_comm _ _

theorem identifier (ok : Accepted .script (sourceFeatures r opts) src n)
    (seen : Seen n (f.node .BindingIdentifier) cfg.strict)
    (mod : cfg.moduleGoal = false) (bound : Pass (boundNames (f.node .BindingIdentifier))) :
    inputs r opts cfg path (f.node .BindingIdentifier) := by
  obtain ⟨address,found,queryAt⟩ := seen
  have state := queryAt []
  rw [List.append_nil] at state
  have query : atPath (scriptIsStrict n) n address = some cfg.strict := by
    rw [state]
    cases cfg.strict <;> rfl
  have valid := (local_checked ok found query).1
  change (if validIdentifier (false || cfg.strict) false (f.node .BindingIdentifier)
    then .ok () else .error .syntaxError : ModuleResult Unit) = .ok () at valid
  rw [Bool.false_or] at valid
  split at valid <;> try contradiction
  rename_i pass
  obtain ⟨_,names⟩ := bound
  obtain ⟨id,rfl,dec⟩ := id_same ok.parsed found rfl names
  exact ⟨id,names,DeclarationAudit.compile_id (by rw [mod,Bool.or_false];exact pass)
    (by rw [mod];exact pass) dec⟩

/-- Translation obligations stop at a pattern or an initializer. Every
identifier bound directly by a parameter, including a rest parameter,
is handled by the source and identifier checks instead. -/
def operands (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tree : Node) : Prop :=
  tree.fold (α := List Nat → Prop) (fun node children path =>
    match node with
    | .production .BindingIdentifier .. => True
    | .production .BindingPattern .. | .production .Initializer .. => inputs r opts cfg path node
    | _ => allAt path 0 children) path

theorem names_split {a b : Declarations.Names}
    (p : Pass (show Declarations.Names from do return (← a) ++ (← b))) : Pass a ∧ Pass b := by
  cases a <;> cases b <;> simp [Pass,Bind.bind,Except.bind] at *

theorem nested (seen : Seen n x cfg.strict) (sub : x.children[i]? = some y)
    (step : ∀ (b : Bool) rest, atPath b x (i::rest) = atPath b y rest) : Seen n y cfg.strict :=
  seen.descend sub (step _)

private theorem named {b : Frame}
    (seen : Seen n (.production .FormalParameter ts ρ [.production .BindingElement us σ
      [.production .SingleNameBinding vs τ (b.node .BindingIdentifier :: extra)]]) cfg.strict) :
    Seen n (b.node .BindingIdentifier) cfg.strict := by
  have elem := nested (y := .production .BindingElement us σ
    [.production .SingleNameBinding vs τ (b.node .BindingIdentifier :: extra)]) seen
    (i := 0) rfl (by intro b rest; cases b <;> rfl)
  have single := nested (y := .production .SingleNameBinding vs τ (b.node .BindingIdentifier :: extra))
    elem (i := 0) rfl (by intro b rest; cases b <;> rfl)
  exact nested single (i := 0) rfl (by intro b rest; cases b <;> rfl)

theorem for_layout (ok : Accepted .script (sourceFeatures r opts) src n)
    (mod : cfg.moduleGoal = false) (layout : Layout nt f)
    (part : nt ∈ [NT.FormalParameters,.FormalParameterList,.FormalParameter,.FunctionRestParameter])
    (seen : Seen n (f.node nt) cfg.strict) (names : Pass (boundNames (f.node nt)))
    (more : operands r opts cfg path (f.node nt)) :
    inputs r opts cfg path (f.node nt) := by
  induction layout generalizing path with
  | empty => exact True.intro
  | formal elem =>
    cases elem with
    | named =>
      exact ⟨⟨⟨identifier ok (named seen) mod names,trivial⟩,trivial⟩,trivial⟩
    | defaultName =>
      exact ⟨⟨⟨identifier ok (named seen) mod names,more.1.1.2⟩,trivial⟩,trivial⟩
    | pattern | defaultPattern => exact more
  | rest binding =>
    cases binding with
    | @named e a σ id _ =>
      have pos : Seen n (id.node .BindingIdentifier) cfg.strict :=
        nested (nested (y := .production .BindingRestElement a σ [.terminal e,id.node .BindingIdentifier]) seen (i := 0) rfl
          (by intro b rest; cases b <;> rfl)) (i := 1) rfl (by intro b rest; cases b <;> rfl)
      exact ⟨⟨trivial,identifier ok pos mod names,trivial⟩,trivial⟩
    | pattern => exact more
  | first _ ih | onlyRest _ ih | plain _ ih =>
    exact ⟨ih (by decide) (nested seen (i := 0) rfl (by intro b rest; cases b <;> rfl)) names more.1,trivial⟩
  | trailing _ _ ih =>
    exact ⟨ih (by decide) (nested seen (i := 0) rfl (by intro b rest; cases b <;> rfl)) names more.1,trivial,trivial⟩
  | more _ _ _ first last | withRest _ _ _ first last =>
    refine ⟨first (by decide) (nested seen (i := 0) rfl (by intro b rest; cases b <;> rfl)) ?_ more.1,
      trivial,last (by decide) (nested seen (i := 2) rfl (by intro b rest; cases b <;> rfl)) ?_ more.2.2.1,trivial⟩
    · exact (names_split (a := _) (b := _) names).1
    · exact (names_split (a := _) (b := _) names).2
  | _ => contradiction

theorem ordinary_names {kind : FunctionDefinitionAudit.Kind}
    {v : FunctionDefinitionAudit.Definition kind}
    (checked : checkFunction cfg v.node = .ok ()) : Pass (boundNames v.params) := by
  rw [FunctionDefinitionAudit.check_function] at checked
  unfold FunctionDefinitionAudit.Definition.early at checked
  cases b : boundNames v.params with
  | ok names => exact ⟨names,rfl⟩
  | error e =>
    have fail : checkParameters cfg.strict false v.params v.body ≠ .ok () := by
      unfold checkParameters
      rw [b]
      cases hasUseStrictDirective v.body <;> cases SourceCode.simpleParameters v.params <;> intro h <;> contradiction
    cases flag : v.nameOK cfg <;> rw [flag] at checked <;> try contradiction
    exact False.elim (fail ((sequence_ok _ _).mp checked).1)

theorem parameter_names (checked : Static cfg d name) : Pass (boundNames d.parameters) := by
  have fn := checked.checked
  cases g : d.generator with
  | false =>
    have v : checkFunction cfg d.ordinary.node = .ok () := by
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | exact fn
    exact ordinary_names v
  | true =>
    have layout : GeneratorDefinitionAudit.Layout d.gkind d.node d.parts := by
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;>
        first | contradiction | exact .named rfl rfl rfl rfl
    have gen : GeneratorDefinition.isGenerator d.node = true := by
      rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> first | contradiction | rfl
    unfold checkFunction at fn
    rw [gen] at fn
    have passes : validGenerator cfg.strict d.node = .ok true := by
      cases v : validGenerator cfg.strict d.node with
      | error => rw [v] at fn; contradiction
      | ok flag => cases flag <;> first | rfl | rw [v] at fn; contradiction
    obtain ⟨names,_,bound,_⟩ := ((layout.accepts cfg.strict).mp passes).2.2.1
    exact ⟨names,bound⟩

theorem parameter_inputs (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path.reverse = some d.node)
    (inheritance : Inherit n path d.node)
    (good : d.Good) (checked : Static (config r (base r) n) d name)
    (more : operands r opts (d.inner (config r (base r) n)) (0::path) d.parameters) :
    inputs r opts (d.inner (config r (base r) n)) (0::path) d.parameters :=
  for_layout ok rfl good.1 (by decide) (seen_params found inheritance) (parameter_names checked) more

/-- Translation of the declaration body at its actual path. A result
with the static lexical and variable names lets the parent derive its
names-valid flag from acceptance. -/
def BodyReady (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (d : Form) : Prop :=
  ∃ program : ScriptBody,
    LoopAudit.compile r opts d.body (1::path) (d.inner cfg) (d.bodyTail cfg) = .ok (.body program) ∧
    lexicallyDeclaredNames d.body = .ok (program.lexical.map LexicalName.name) ∧
    varDeclaredNames d.body = .ok (program.variables.flatMap IR.VarDecl.names) ∧
    program.freeBreak = false ∧ program.freeContinue = false

def OperandChildren (r : Realm) (opts : Options) (n : Node) (path : List Nat) (x : Node) : Prop :=
  let cfg := config r (base r) n
  ∀ d : Form, x = d.node → d.Good → ∀ id, Static cfg d id →
    operands r opts (d.inner cfg) (0::path) d.parameters ∧ BodyReady r opts cfg path d

def OperandsReady (r : Realm) (opts : Options) (n y : Node) (s : Site) (k : NT) : Prop :=
  Item y s.tree → s.tree.symbol = some k → OperandChildren r opts n s.path s.tree

theorem children_of_operands (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n path.reverse = some x) (inheritance : Inherit n path x)
    (ready : OperandChildren r opts n path x) : Children r opts n path x := by
  intro d eq good id stat
  obtain ⟨more,program,body,lex,vars,brk,cont⟩ := ready d eq good id stat
  subst x
  exact ⟨program,parameter_inputs ok found inheritance good stat more,body,lex,vars,brk,cont⟩

theorem ready_of_operands (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (more : OperandsReady r opts n y s k) : Ready r opts n y s k :=
  fun loc tag => children_of_operands ok req.occurrence req.inheritance (more loc tag)

theorem local_of_operands (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (m : k ∈ kinds) (more : OperandsReady r opts n y s k) :
    Local r opts (config r (base r) n) y s :=
  local_of_ready ok req m (ready_of_operands ok req more)

theorem empty_body (empty : ∃ ts ρ, d.code.children = [.production .FunctionStatementList ts ρ []]) :
    BodyReady r opts cfg path d := by
  obtain ⟨ts,ρ,h⟩ := empty
  rcases d with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,xs⟩,_⟩
  all_goals change xs = _ at h; subst xs
  all_goals exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.StatementAudit.Hoistable
