module

public import Ecma262.Runtime.ExpressionCoverage.Classes
public import Ecma262.Runtime.ExpressionCoverage.ObjectsProperty

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Fields
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Row Retained)
open DeclarationAudit (childrenAt children_cons children_nil)
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {root x y key code : Node} {xs : List Node}
    {ts : Stream} {ρ : Env} {path : List Nat} {k : NT} {ps : List Piece}
    {name : IR.MethodKey} {e : Syntax.Expr} {init : Option Node}

/-- Both computed keys and initializer right-hand sides are ordinary
assignment expressions, each at a proper descendant of the field. -/
def Ready (ctx : Context) (root : Node) :=
  ∀ x, Below root x → Input ctx .AssignmentExpression x → Typed ctx x

theorem grammar (p : Input ctx .FieldDefinition (.production .FieldDefinition ts ρ xs)) :
    ∃ atoms ∈ rows ctx.grammar .FieldDefinition, Row ctx.grammar atoms xs := by
  have gen := p.generated
  generalize eq : Node.production .FieldDefinition ts ρ xs = y at gen
  cases gen with
  | make lic step mask =>
    obtain ⟨r,mem,f⟩ := Layouts.layout rfl lic
    refine ⟨r,mem,?_⟩
    cases step with
    | unchanged =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project f (StatementAudit.unchanged _) _
    | production below =>
      rw [LegacyAudit.production] at eq
      cases eq
      exact StatementAudit.Bindings.project f below _
    | assignment _ _ context => simp [Supplemental.assignmentContext] at context

theorem sub (p : Input ctx .FieldDefinition (.production .FieldDefinition ts ρ xs))
    (m : x ∈ xs) (gen : Retained ctx.grammar k x) : Input ctx k x := by
  refine ⟨gen,p.valid.child m ?_⟩
  intro suffix
  cases x <;> generalize ctx.cfg.strict = b <;> cases b <;> rfl

/-- Even when a public key's literal cannot fit in a String, retain its
exact source and deferred conversion. The private alternative requires
the actual decoded StringValue. -/
inductive KeySource (r : Realm) : Node → IR.MethodKey → Prop
  | property (origin : ObjectLiteralAudit.Origin r propertyName literal) :
      KeySource r (.production .ClassElementName u σ [propertyName]) (.property literal)
  | privateIdentifier {id : JSString} (spell : identifierStringValue (.token .PrivateIdentifier t ns) = some id) :
      KeySource r (.production .ClassElementName u σ [.token .PrivateIdentifier t ns]) (.privateIdentifier id)

theorem key_compiled (p : Input ctx .ClassElementName x)
    (loc : Within root x) (ready : Ready ctx root) (path : List Nat) :
    ∃ name, Gives ctx path x (ClassAudit.keyPart name) ∧ KeySource ctx.realm x name := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := Objects.grammar p (by decide)
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call gen last =>
    cases last
    have input := Objects.sub p (by decide) (.head _) gen
    obtain ⟨key,ok,origin⟩ := Objects.propertyOfExpr input (loc.child (.head _)).position ready path
    exact ⟨.property key,(ClassAudit.compile_key _).trans ok,.property origin⟩
  · cases h with | token last =>
    cases last
    have priv := (Objects.valid_sub p (by decide) (.head _)).here.2
    obtain ⟨id,spell⟩ := (MethodDefinitionAudit.token_success _ _ _ _ _).mp priv
    exact ⟨.privateIdentifier id,MethodDefinitionAudit.private_name spell,.privateIdentifier spell⟩

/-- The stored node is the complete Initializer, including the equals
sign. The compiler checks its operand now, yet stores the syntax for a
later closure call. Both visits use exactly the same expression path. -/
structure Initializer (ctx : Context) (code : Node) (path : List Nat) (rhs : Node)
    (e : Syntax.Expr) : Prop where
  input : Input ctx .Initializer code
  shape : ∃ u σ w, code = .production .Initializer u σ [.terminal w,rhs] ∧ spelling w = [61]
  expr : Input ctx .AssignmentExpression rhs
  operand : Gives ctx (1::1::path) rhs (.expr e)
  compiled : Gives ctx (1::path) code (.expr e)
  metadata : Metadata ctx rhs e

theorem init_compiled (p : Input ctx .Initializer code) (loc : Within root code)
    (ready : Ready ctx root) (path : List Nat) : ∃ rhs e, Initializer ctx code path rhs e := by
  obtain ⟨u,σ,w,rhs,shape,spell,expr,outputs⟩ := Yield.initialized p
    (fun x m => ready x (loc.child m))
  obtain ⟨e,operand,compiled,info⟩ := outputs (1::path) false
  exact ⟨rhs,e,p,⟨u,σ,w,shape,spell⟩,expr,operand,compiled,info⟩

structure Field (ctx : Context) (x : Node) (path : List Nat) (name : IR.MethodKey)
    (init : Option Node) : Prop where
  input : Input ctx .FieldDefinition x
  source : ∃ key, x.children = key :: init.toList ∧
    KeySource ctx.realm key name ∧ Gives ctx (0::path) key (ClassAudit.keyPart name)
  body : ∀ code, init = some code → ∃ rhs e, Initializer ctx code path rhs e
  compiled : Gives ctx path x (.member (.field name init path))

theorem assemble (parts : childrenAt ctx.realm ctx.opts ctx.cfg path 0 xs = .ok ps)
    (build : ClassAudit.Build ctx.realm ctx.cfg (.production .FieldDefinition ts ρ xs)
      path .FieldDefinition ps (.member (.field name init path))) :
    Gives ctx path (.production .FieldDefinition ts ρ xs) (.member (.field name init path)) := by
  refine (ClassAudit.compile_at .FieldDefinition (by decide) (by decide) trivial ?_).trans
    (ClassAudit.built build)
  simp only [pieces,Bool.false_and,Bool.and_false,show (NT.FieldDefinition == .IfStatement) = false from rfl,
    Bool.false_eq_true,ite_false]
  exact parts

theorem field (p : Input ctx .FieldDefinition x) (ready : Ready ctx x) (path : List Nat) :
    ∃ name init, Field ctx x path name init := by
  obtain ⟨_,_,_,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p
  change row ∈ [_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with | call gen last =>
    cases last
    have input := sub p (.head _) gen
    obtain ⟨name,done,source⟩ := key_compiled input (child (.head _)).position ready (0::path)
    exact ⟨name,none,p,⟨_,rfl,source,done⟩,(fun _ bad => nomatch bad),
      assemble (children_cons done children_nil) .noInit⟩
  · cases h with | call gen next =>
    cases next with | call body last =>
    cases last
    have input := sub p (.head _) gen
    have initInput := sub p (.tail _ (.head _)) body
    obtain ⟨name,done,source⟩ := key_compiled input (child (.head _)).position ready (0::path)
    obtain ⟨rhs,e,init⟩ := init_compiled initInput (child (.tail _ (.head _))).position ready path
    refine ⟨name,some _,p,⟨_,rfl,source,done⟩,?_,
      assemble (children_cons done (children_cons init.compiled children_nil)) (.init rfl)⟩
    intro code eq
    cases eq
    exact ⟨rhs,e,init⟩

theorem member (p : Input ctx .FieldDefinition x) (ready : Ready ctx x) (path : List Nat) :
    ∃ m, compile ctx.realm ctx.opts x path ctx.cfg false = .ok (.member m) := by
  obtain ⟨_,_,certificate⟩ := field p ready path
  exact ⟨_,certificate.compiled⟩

end Ecma262.Runtime.ExpressionCoverage.Classes.Fields
