module

public import Ecma262.Runtime.ExpressionCoverage.Classes.Fields
public import Ecma262.Runtime.ExpressionCoverage.ObjectsMethods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Classes.Methods
open Grammar ScriptSyntax LoopAudit SourceCode MethodDefinitionAudit
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x root : Node} {path : List Nat} {name : IR.MethodKey}
    {core : Node} {k : MethodDefinitionAudit.Kind} {p : Parts}
    {entry : Entry} {features : Features} {src : Source}

/-- Reuse the six method grammar forms and the parameter and body
proofs shared with object literals. The class key has its own proof:
private names and direct super calls are not rejected by an object
literal's placement rule. The ClassTail supplies the class rules. -/
structure Certificate (ctx : Context) (x : Node) (path : List Nat)
    (k : MethodDefinitionAudit.Kind) (core : Node) (p : Parts) (name : IR.MethodKey) : Prop where
  input : Input ctx .MethodDefinition x
  shape : Definition k x core p
  operands : Operands k p
  key : Fields.KeySource ctx.realm p.key name
  body : ∃ program, Inputs ctx.realm ctx.opts ctx.cfg path k p name program ∧
    checkFunction ctx.cfg core = .ok ()
  compiled : Gives ctx path x (.member (k.member (p.tree ctx.cfg k core path) name))

theorem build (input : Input ctx .MethodDefinition x)
    (keys : Fields.Ready ctx x) (method : Objects.Method ctx x) (path : List Nat) :
    ∃ k core p name, Certificate ctx x path k core p name := by
  obtain ⟨k,core,p,d,ops⟩ := Objects.method_form input.generated
  obtain ⟨key,whereIs⟩ := Objects.method_key input (.self _) d
  obtain ⟨name,compiled,source⟩ := Fields.key_compiled key whereIs keys (2::path)
  obtain ⟨program,body⟩ := method k core p d ops path
  have args : Inputs ctx.realm ctx.opts ctx.cfg path k p name program :=
    ⟨compiled,body.params,body.body,body.lexical,body.labels,body.clean⟩
  obtain ⟨_,_,_,done⟩ := d.checked (tail := false) ops args body.check
  exact ⟨k,core,p,name,input,d,ops,source,⟨program,args,body.check⟩,done⟩

theorem member (input : Input ctx .MethodDefinition x)
    (keys : Fields.Ready ctx x) (method : Objects.Method ctx x) (path : List Nat) :
    ∃ m, Gives ctx path x (.member m) := by
  obtain ⟨_,_,_,_,cert⟩ := build input keys method path
  exact ⟨_,cert.compiled⟩

def Ready (ctx : Context) (root : Node) :=
  ∀ x, Below root x → Input ctx .MethodDefinition x → Objects.Method ctx x

def Blocks (ctx : Context) (root : Node) :=
  ∀ x, Below root x → Input ctx .ClassStaticBlock x → ∀ path, ∃ m, Gives ctx path x (.member m)

theorem blocks_absent (noBlocks : root.contains .ClassStaticBlock = false) :
    Blocks ctx root := by
  intro x whereIs p
  obtain ⟨_,_,_,rfl⟩ := p.shape
  exact False.elim (Bool.noConfusion (noBlocks.symm.trans (whereIs.position.contains rfl)))

theorem local_member {j : NT} (ih : Smaller ctx root)
    (methods : Ready ctx root) (blocks : Blocks ctx root)
    (whereIs : Below root x) (kind : j ∈ memberKinds) (input : Input ctx j x)
    (path : List Nat) : ∃ m, Gives ctx path x (.member m) := by
  simp only [memberKinds,StatementAudit.Classes.elementKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl
  · exact member input ((Fields.ready ih).below whereIs.position) (methods x whereIs input) path
  · exact Fields.member input ((Fields.ready ih).below whereIs.position) path
  · exact blocks x whereIs input path

theorem children (ih : Smaller (strict ctx) root) (methods : Ready (strict ctx) root)
    (blocks : Blocks (strict ctx) root) : Classes.Children ctx root where
  heritage _ _ _ _ z _ whereIs p := (ih z whereIs).typed (by decide) (by decide) p
  member _ _ _ _ _ _ whereIs _ kind p path := local_member ih methods blocks whereIs kind p path

/-- This form also applies in modules and eval. It needs no script
assumptions for the key, placement, heritage, fields or class checks. -/
theorem of_methods (p : Input ctx .ClassExpression x)
    (ok : CheckedTree entry features src root) (loc : Within root x)
    (ih : Smaller (strict ctx) x) (methods : Ready (strict ctx) x)
    (blocks : Blocks (strict ctx) x) : Typed ctx x :=
  of_accepted ok loc (children ih methods blocks) p

end Ecma262.Runtime.ExpressionCoverage.Classes.Methods
