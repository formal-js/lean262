module

public import Ecma262.Runtime.ExpressionCoverage.Primary
public import Ecma262.Runtime.ExpressionCoverage.Functions
public import Ecma262.Runtime.ExpressionCoverage.Classes
public import Ecma262.Runtime.ObjectLiteralAudit.Execution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Defining

open Grammar ScriptSyntax LoopAudit ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : Context} {x y : Node} {k : NT} {path : List Nat} {tail : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {ys : List Node}

def kinds := [NT.FunctionExpression,.GeneratorExpression,.ClassExpression,
  .AsyncFunctionExpression,.AsyncGeneratorExpression]

/-- The five cross-references in § Function Defining Expressions, in
the generated primary grammar's order. Only the class inherits the
surrounding Yield and Await parameters. -/
theorem rules (c : Config) :
    ((productions c .PrimaryExpression).filter fun rule => match rule.rhs with
      | [.call j _] => kinds.contains j | _ => false) =
      [⟨[],[.call .FunctionExpression []],.always⟩,
       ⟨[],[.call .ClassExpression [.pass .Yield,.pass .Await]],.always⟩,
       ⟨[],[.call .GeneratorExpression []],.always⟩,
       ⟨[],[.call .AsyncFunctionExpression []],.always⟩,
       ⟨[],[.call .AsyncGeneratorExpression []],.always⟩] := rfl

/-- Direct primary alternatives only. Parenthesized expressions propagate
the inner expression's result separately. -/
def direct : Node → Bool
  | .production .PrimaryExpression _ _ [.production j ..] => kinds.contains j
  | _ => false

theorem head (p : Input ctx .PrimaryExpression x) (yes : direct x = true) :
    ∃ ts ρ j us σ ys, x = .production .PrimaryExpression ts ρ [.production j us σ ys] ∧
      j ∈ kinds ∧ Input ctx j (.production j us σ ys) := by
  obtain ⟨_,_,_,rfl,h⟩ := Primary.head p
  cases h with
  | thisWord | regexp => contradiction
  | operand _ generated _ =>
    exact ⟨_,_,_,_,_,_,rfl,List.contains_iff_mem.mp yes,
      Primary.input_child p (by decide) (.head _) generated⟩

theorem cases_kind (m : k ∈ kinds) :
    k ∈ Primary.direct ∧ (k = .ClassExpression ∨ k ∈ Functions.kinds) := by
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl <;> decide

/-- Ordinary and async expressions use ordinary function instantiation.
Both generator alternatives use generator instantiation. A class routes
to ClassDefinitionEvaluation through ClassExpressionEvaluation. -/
inductive Definition where
  | function (tree : OrdinaryFunctionSyntax)
  | generator (tree : OrdinaryFunctionSyntax)
  /-- A ClassExpression lowered at `cfg` from `node`, with its heritage and
  elements. -/
  | classDef (node : Node) (cfg : Config) (heritage : Option IR.Code) (elements : List IR.ClassElement)

namespace Definition

def goal : Definition → NT
  | .function tree => Functions.goal tree.asynchronous false
  | .generator tree => Functions.goal tree.asynchronous true
  | .classDef .. => .ClassExpression

def expr (d : Definition) (id : Option JSString) : Syntax.Expr :=
  match d with
  | .function tree => functionExpression tree id
  | .generator tree => GeneratorDefinitionAudit.expression tree id
  | .classDef node cfg h es =>
    classExpression (sourceText node.span) h es (.ofConfig {cfg with strict := true}) id

/-- Instantiation reads the realm of a class's heritage and element keys. -/
def instantiate (d : Definition) (r : Realm) (id : Option JSString)
    (name : Option (Key ⊕ PrivateName)) : Program Value :=
  match d with
  | .function tree => instantiateOrdinaryFunctionExpression tree id name
  | .generator tree => instantiateGeneratorFunctionExpression tree id name
  | .classDef node cfg h es => classExpressionEvaluation (ClassAudit.syntaxTree r cfg node h es) id name

theorem evaluation (d : Definition) (id : Option JSString) (r : Realm) :
    (d.expr id).eval r = (do return .value (← d.instantiate r id none)) := by
  cases d with
  | classDef => exact classExpression_eval ..
  | _ => rfl

theorem named (d : Definition) (r : Realm) :
    (d.expr none).named r = some (fun name => d.instantiate r none (some name)) := by
  cases d with
  | classDef => exact classExpression_named ..
  | _ => rfl

theorem explicit (d : Definition) (r : Realm) (s : JSString) : (d.expr (some s)).named r = none := by
  cases d with
  | classDef => exact classExpression_named ..
  | _ => rfl

theorem flags (d : Definition) (id : Option JSString) :
    (d.expr id).functionDefinition = true ∧ (d.expr id).hasName = id.isSome ∧
      (d.expr id).isAnonymousFunctionDefinition = id.isNone := by
  cases d <;> cases id <;> exact ⟨rfl,rfl,rfl⟩

theorem assignment (d : Definition) (r : Realm) (s : JSString) :
    ((d.expr none).rhs r).evaluate r (some s) = d.instantiate r none (some (.inl (.str s))) := by
  rw [IR.Expr.rhs_eq,named d r]
  rfl

theorem value (d : Definition) (δ : Dispatch) (r : Realm) (id : Option JSString) :
    run δ (evalValue r ((d.expr id).eval r)) = run δ (d.instantiate r id none) := by
  rw [evaluation,run_eval]
  unfold evaluateValue
  change followed (run δ (Program.bind (d.instantiate r id none)
    (fun v => .done (Operand.value v)))) _ = _
  rw [run_bind]
  have plain (v : Value) : valueOf δ r (.value v) = success v :=
    followed_success (v,Operand.value v) _
  simp only [ArgumentAudit.followed_assoc,run_done,followed_success,plain,
    ArgumentAudit.followed_done]

/-- An assignment site supplies a string name only when there is no
explicit binding. Equality of effects includes abrupt completions,
final heaps and failures to produce a finite run. -/
theorem rhs (d : Definition) (δ : Dispatch) (r : Realm) (id inferred : Option JSString) :
    run δ (((d.expr id).rhs r).evaluate r inferred) =
      run δ (d.instantiate r id (if id.isSome then none else inferred.map fun s => .inl (.str s))) := by
  cases id with
  | none =>
    cases inferred with
    | none => rw [IR.Expr.rhs_eq,named d r]; exact value d δ r none
    | some s => rw [assignment]; rfl
  | some s =>
    rw [IR.Expr.rhs_eq,explicit d r]
    exact value d δ r (some s)

/-- Public and private class fields pass the exact evaluated name to
NamedEvaluation. An explicitly named function retains its own name. -/
theorem field (d : Definition) (δ : Dispatch) (r : Realm) (id : Option JSString)
    (key : Key ⊕ PrivateName) :
    run δ (evaluateClassFieldInitializer r key (d.expr id)) =
      run δ (d.instantiate r id (if id.isSome then none else some key)) := by
  cases id with
  | none => rw [evaluateClassFieldInitializer,named d r]; rfl
  | some s =>
    rw [evaluateClassFieldInitializer,explicit d r]
    exact value d δ r (some s)

/-- PropertyDefinitionEvaluation computes the key before inferring a name.
A literal __proto__ setter skips name inference, while computed keys
(including the String "__proto__") are ordinary properties. -/
theorem pair (d : Definition) (δ : Dispatch) (r : Realm) (id : Option JSString)
    (obj : ObjectId) (name : LiteralName) (json : Bool) :
    run δ (LiteralObjects.definePair r obj name ((d.expr id).eval r) ((d.expr id).named r) json) =
      followed (run δ name.eval) fun k =>
        let setter := LiteralObjects.protoSetter json name.computed k
        followed (run δ (d.instantiate r id (if id.isSome || setter then none else some (.inl k))))
          (ObjectLiteralAudit.install δ obj setter k) := by
  rw [ObjectLiteralAudit.run_pair,ObjectLiteralAudit.pair]
  congr 1
  funext k
  unfold LiteralObjects.protoSetter
  dsimp only
  congr 1
  have ordinary := value d δ r id
  rw [run_eval] at ordinary
  cases id with
  | some s => rw [ObjectLiteralAudit.value.eq_def,explicit d r]; exact ordinary
  | none =>
    rw [ObjectLiteralAudit.value.eq_def,named d r]
    cases (!json && !name.computed && k == key "__proto__") <;> first | rfl | exact ordinary

end Definition

def ofForm (cfg : Config) (path : List Nat) (f : Functions.Form) : Definition :=
  if f.generator then .generator (f.parts.syntaxTree f.gkind cfg f.node path)
  else .function (f.ordinary.tree cfg path)

/-- Source and grammar witnesses retained by the compiled expression. -/
inductive Origin (ctx : Context) (path : List Nat) : Node → Definition → Prop where
  | fn (f : Functions.Form) (good : f.Good) :
      Origin ctx path f.node (ofForm ctx.cfg path f)
  | cls {ts : Grammar.Stream} {ρ : Env} {ys : List Node} (h : Option IR.Code)
      (es : List IR.ClassElement)
      (source : ClassAudit.Corresponds (ClassAudit.syntaxTree ctx.realm ctx.cfg
        (.production .ClassExpression ts ρ ys) h es) (.production .ClassExpression ts ρ ys)) :
      Origin ctx path (.production .ClassExpression ts ρ ys)
        (.classDef (.production .ClassExpression ts ρ ys) ctx.cfg h es)

theorem Origin.goal {d : Definition} (h : Origin ctx path y d) : y.symbol = some d.goal := by
  cases h with
  | fn f _ => rcases f with ⟨_|_,_|_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> rfl
  | cls => rfl

theorem form_name (f : Functions.Form) :
    Grammar.Classes.child f.node .BindingIdentifier = f.name := by
  rcases f with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl

theorem form_expr (f : Functions.Form) (cfg : Config) (path : List Nat) :
    (ofForm cfg path f).expr (Classes.binding f.node) = f.output cfg path := by
  rw [Classes.binding,form_name,ofForm,Functions.Form.output]
  cases f.generator <;> rfl

def ChildReady (ctx : Context) (k : NT) (y : Node) :=
  if k = .ClassExpression then Classes.Tails ctx y else Functions.Ready ctx y

def Ready (ctx : Context) (x : Node) :=
  ∀ y ∈ x.children, ∀ j ∈ kinds, Input ctx j y → ChildReady ctx j y

structure Compiled (ctx : Context) (y : Node) (path : List Nat) (tail : Bool)
    (d : Definition) : Prop where
  source : Origin ctx path y d
  name : (Classes.binding y).isSome = (Grammar.Classes.child y .BindingIdentifier).isSome
  code : compile ctx.realm ctx.opts y path ctx.cfg tail = .ok (.expr (d.expr (Classes.binding y)))
  metadata : Metadata ctx y (d.expr (Classes.binding y))

private theorem same_name (d : Definition)
    (anon : (d.expr (Classes.binding y)).isAnonymousFunctionDefinition =
      (Grammar.Classes.child y .BindingIdentifier).isNone) :
    (Classes.binding y).isSome = (Grammar.Classes.child y .BindingIdentifier).isSome := by
  have h := (d.flags (Classes.binding y)).2.2.symm.trans anon
  generalize Classes.binding y = a at *
  generalize Grammar.Classes.child y .BindingIdentifier = b at *
  cases a <;> cases b <;> first | rfl | contradiction

theorem child (p : Input ctx k y) (m : k ∈ kinds) (ready : ChildReady ctx k y)
    (path : List Nat) (tail : Bool) : ∃ d, Compiled ctx y path tail d := by
  rcases (cases_kind m).2 with rfl|func
  · obtain ⟨h,es,code,src,anon,info⟩ := Classes.translation p ready path tail
    obtain ⟨_,_,_,rfl⟩ := p.shape
    exact ⟨_,.cls h es src,same_name (.classDef _ ctx.cfg h es) anon,code,info⟩
  · have no : k ≠ .ClassExpression := by
      intro e
      subst k
      exact (by decide : NT.ClassExpression ∉ Functions.kinds) func
    rw [ChildReady,ite_eq_right no] at ready
    obtain ⟨f,rfl,good⟩ := Functions.shape p func
    obtain ⟨checks,more⟩ := ready f rfl good
    obtain ⟨program,h⟩ := more path
    refine ⟨ofForm ctx.cfg path f,.fn f good,same_name (ofForm ctx.cfg path f) ?_,?_,?_⟩
    · rw [form_expr,form_name,(Functions.inference p.valid path).2,Functions.Form.name]
      cases f.binding <;> rfl
    · rw [form_expr]; exact Functions.compile good p.valid checks h tail
    · rw [form_expr]; exact Functions.metadata f ctx path

variable {d : Definition}

theorem Compiled.primary (m : k ∈ kinds)
    (h : Compiled ctx (.production k us σ ys) (0::path) tail d) :
    compile ctx.realm ctx.opts (.production .PrimaryExpression ts ρ [.production k us σ ys])
      path ctx.cfg tail =
      .ok (.expr (d.expr (Classes.binding (.production k us σ ys)))) ∧
    Metadata ctx (.production .PrimaryExpression ts ρ [.production k us σ ys])
      (d.expr (Classes.binding (.production k us σ ys))) := by
  have pass := (cases_kind m).1
  refine ⟨?_,?_,?_,?_⟩
  · apply LogicalAudit.compile_chain (by decide)
    simpa only [LoopAudit.compile,LogicalAudit.compile,
      show (NT.PrimaryExpression != .CoalesceExpressionHead) = true by rfl,Bool.and_true] using h.code
  · rw [assignmentTargetType,Primary.same_shape pass]; exact h.metadata.target
  · rw [Primary.same_shape pass]; exact h.metadata.deletion
  · rw [isIdentifierRef,Primary.same_shape pass]; exact h.metadata.identifier

/-- Actual primary compilation, including the intermediate piece at child
index zero and the expression's source syntax and binding. -/
theorem translation (p : Input ctx .PrimaryExpression x) (yes : direct x = true)
    (ready : Ready ctx x) (path : List Nat) (tail : Bool) :
    ∃ y, ∃ d : Definition, x.children = [y] ∧ Input ctx d.goal y ∧ Compiled ctx y (0::path) tail d ∧
      compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.expr (d.expr (Classes.binding y))) ∧
      Metadata ctx x (d.expr (Classes.binding y)) := by
  obtain ⟨_,_,j,_,_,_,rfl,m,sub⟩ := head p yes
  obtain ⟨d,h⟩ := child sub m (ready _ (.head _) _ m sub) (0::path) tail
  refine ⟨_,d,rfl,?_,h,h.primary m⟩
  have same : j = d.goal := Option.some.inj h.source.goal
  rw [← same]
  exact sub

theorem typed (p : Input ctx .PrimaryExpression x) (yes : direct x = true)
    (ready : Ready ctx x) : Typed ctx x := by
  intro path tail
  obtain ⟨_,_,_,_,_,code,info⟩ := translation p yes ready path tail
  exact ⟨_,code,info⟩

/-- HasName inspects only the expression's own binding. A binding in a
parameter, method, class body or nested declaration cannot supply it. -/
theorem Compiled.inference (h : Compiled ctx y path tail d) :
    (d.expr (Classes.binding y)).functionDefinition = true ∧
    (d.expr (Classes.binding y)).hasName = (Grammar.Classes.child y .BindingIdentifier).isSome ∧
    (d.expr (Classes.binding y)).isAnonymousFunctionDefinition =
      (Grammar.Classes.child y .BindingIdentifier).isNone := by
  obtain ⟨a,b,c⟩ := d.flags (Classes.binding y)
  refine ⟨a,b.trans h.name,c.trans ?_⟩
  have eq := h.name
  generalize Classes.binding y = s at *
  generalize Grammar.Classes.child y .BindingIdentifier = t at *
  cases s <;> cases t <;> first | rfl | contradiction

theorem translated (p : Input ctx .PrimaryExpression x) (yes : direct x = true)
    (ready : Ready ctx x) (path : List Nat) :
    ∃ y, ∃ d : Definition, x.children = [y] ∧ Input ctx d.goal y ∧
      Compiled ctx y (0::path) (Tail.functionRoot ctx.cfg.strict x) d ∧
      translateBody ctx.realm ctx.cfg ctx.opts x path =
        .ok (.expr (d.expr (Classes.binding y))) := by
  obtain ⟨_,_,same,sub,h,code,_⟩ := translation p yes ready path (Tail.functionRoot ctx.cfg.strict x)
  refine ⟨_,_,same,sub,h,?_⟩
  rw [translateBody,runtimeCoversReady_eq,Supplemental.normalize_complete p.valid.complete,p.valid.complete]
  exact code

/-- In a refined expression, each one-child expression layer relays the
definition. The parenthesized and initializer productions select child
one. The indices are stored inside out, matching the compiler's paths. -/
inductive Encloses (primary : Node) : Node → List Nat → Prop where
  | here : Encloses primary primary []
  | chain {ts : Grammar.Stream} {ρ : Env} {j : NT} {tree : Node} {route : List Nat}
      (level : j ∈ LogicalAudit.chainLevels) (inner : Encloses primary tree route) :
      Encloses primary (.production j ts ρ [tree]) (route ++ [0])
  | group {ts l r : Grammar.Stream} {ρ : Env} {tree : Node} {route : List Nat}
      (left : spelling l = [40]) (right : spelling r = [41])
      (expr : tree.symbol = some .Expression) (inner : Encloses primary tree route) :
      Encloses primary (.production .ParenthesizedExpression ts ρ [.terminal l,tree,.terminal r])
        (route ++ [1])
  | initial {ts eq : Grammar.Stream} {ρ : Env} {tree : Node} {route : List Nat}
      (equals : spelling eq = [61]) (expr : tree.symbol = some .AssignmentExpression)
      (inner : Encloses primary tree route) :
      Encloses primary (.production .Initializer ts ρ [.terminal eq,tree]) (route ++ [1])

variable {root : Node} {route : List Nat}

/-- No grouped function or class has IsIdentifierRef set. The compiler's
operation of clearing this bit leaves all the name metadata intact. -/
theorem Encloses.compile {binding : Option JSString} (h : Encloses x root route)
    (base : ∀ tail, LoopAudit.compile ctx.realm ctx.opts x (route ++ path) ctx.cfg tail =
      .ok (.expr (d.expr binding))) (tail : Bool) :
    LoopAudit.compile ctx.realm ctx.opts root path ctx.cfg tail = .ok (.expr (d.expr binding)) := by
  induction h generalizing path tail with
  | here => exact base tail
  | chain level _ ih =>
    apply LogicalAudit.compile_chain level
    exact ih (path := 0::path) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using base) _
  | @group ts l r ρ tree route left right _ _ ih =>
    have same : {d.expr binding with isIdentifierRef := false} = d.expr binding := by
      cases d <;> rfl
    have grouped := Primary.group_program (ts := ts) (ρ := ρ) left right (ih (path := 1::path)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using base) tail)
    rw [same] at grouped
    exact grouped
  | initial _ _ _ ih =>
    have rhs := ih (path := 1::path)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using base) false
    cases tail <;> exact DeclarationAudit.compile_initializer rhs

theorem Origin.no_tail (h : Origin ctx path y d) :
    LoopAudit.compile ctx.realm ctx.opts y path ctx.cfg tail =
      LoopAudit.compile ctx.realm ctx.opts y path ctx.cfg false := by
  cases h with
  | fn f _ =>
    rcases f with ⟨_|_,_|_,_,_,_,_,_,_|_,_,_,_,_,_,_,_,_⟩ <;> rfl
  | @cls ts ρ ys h es src =>
      have off (i : Nat) : Tail.child .ClassExpression ys i = false := by
        simp [Tail.child]
        split <;> rfl
      have eq : pieces ctx.realm ctx.opts .ClassExpression ys path (Classes.strict ctx).cfg tail =
          pieces ctx.realm ctx.opts .ClassExpression ys path (Classes.strict ctx).cfg false := by
        simp only [pieces,off,Bool.and_false,Bool.false_and]
      conv =>
        lhs; unfold LoopAudit.compile; rw [Node.fold]; delta compileNode; whnf; arg 2
        change pieces ctx.realm ctx.opts .ClassExpression ys path (Classes.strict ctx).cfg tail
        rw [eq]
      rfl

/-- The handoff to the exact instantiation algorithm persists through
arbitrarily many nested parentheses, chain layers and an initializer.
At a given source path the defining expression itself never depends on
whether the enclosing expression is evaluated in tail position. -/
theorem enclosed (p : Input ctx .PrimaryExpression x) (yes : direct x = true)
    (ready : Ready ctx x) (h : Encloses x root route) (path : List Nat) :
    ∃ y, ∃ d : Definition, x.children = [y] ∧ Input ctx d.goal y ∧
      Origin ctx (0::(route ++ path)) y d ∧
      (d.expr (Classes.binding y)).hasName = (Grammar.Classes.child y .BindingIdentifier).isSome ∧
      (d.expr (Classes.binding y)).isAnonymousFunctionDefinition =
        (Grammar.Classes.child y .BindingIdentifier).isNone ∧
      ∀ tail, LoopAudit.compile ctx.realm ctx.opts root path ctx.cfg tail =
        .ok (.expr (d.expr (Classes.binding y))) := by
  obtain ⟨y,d,shape,sub,compiled,_,_⟩ := translation p yes ready (route ++ path) false
  obtain ⟨_,name,anon⟩ := compiled.inference
  refine ⟨y,d,shape,sub,compiled.source,name,anon,h.compile ?_⟩
  intro tail
  obtain ⟨ts,ρ,ys,rfl⟩ := p.shape
  change ys = [y] at shape
  subst ys
  apply LogicalAudit.compile_chain (by decide)
  change LoopAudit.compile ctx.realm ctx.opts y (0::(route ++ path)) ctx.cfg (tail && NT.PrimaryExpression != .CoalesceExpressionHead) = _
  rw [compiled.source.no_tail]
  exact compiled.code

/-- With the primary expression supplied by ParseText, including lexical
goals, ASI and supplemental parsing, actual ScriptSyntax translation
hands evaluation to the instantiation algorithm for that expression.
The local validity and child obligations cover static checks and the
independent compilations of the enclosed parameters and body or tail. -/
theorem from_text {args : List Argument} {src : Source}
    (text : ASI.RefinedText ctx.grammar .PrimaryExpression args src x)
    (valid : Valid ctx x) (yes : direct x = true) (ready : Ready ctx x) (path : List Nat) :
    ∃ y, ∃ d : Definition, x.children = [y] ∧ Input ctx d.goal y ∧
      Origin ctx (0::path) y d ∧
      translateBody ctx.realm ctx.cfg ctx.opts x path =
        .ok (.expr (d.expr (Classes.binding y))) ∧
      (d.expr (Classes.binding y)).functionDefinition = true ∧
      (d.expr (Classes.binding y)).hasName = (Grammar.Classes.child y .BindingIdentifier).isSome ∧
      (d.expr (Classes.binding y)).isAnonymousFunctionDefinition =
        (Grammar.Classes.child y .BindingIdentifier).isNone ∧
      ∀ δ, run δ (evalValue ctx.realm ((d.expr (Classes.binding y)).eval ctx.realm)) =
        run δ (d.instantiate ctx.realm (Classes.binding y) none) := by
  have p : Input ctx .PrimaryExpression x := by
    refine ⟨?_,valid⟩
    cases text with
    | parsed _ parse _ refined => exact Primary.fromParse parse refined.refines _
  obtain ⟨y,d,single,sub,h,code⟩ := translated p yes ready path
  obtain ⟨fn,name,anon⟩ := h.inference
  exact ⟨y,d,single,sub,h.source,code,fn,name,anon,fun δ => d.value δ _ _⟩

end Ecma262.Runtime.ExpressionCoverage.Defining
