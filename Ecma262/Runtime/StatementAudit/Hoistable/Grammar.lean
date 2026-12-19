module

public import Ecma262.Runtime.StatementAudit.Hoistable.Scope
public import Ecma262.Runtime.FunctionDefinitionAudit.Agreement
public import Ecma262.Runtime.GeneratorDefinitionAudit.Checks

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Hoistable
open Grammar ASI SourceAgreement.Localization ParameterAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def goal (a g : Bool) :=
  if g then (GeneratorDefinitionAudit.Kind.mk a true).goal
  else if a then NT.AsyncFunctionDeclaration else NT.FunctionDeclaration

/-- Source operands of a named declaration. The three wrapper productions
for async and generator bodies contain a separate FunctionBody. -/
structure Form where
  async : Bool
  generator : Bool
  span : Grammar.Stream
  env : Env
  start : Grammar.Stream
  keyword : Token
  star : Grammar.Stream
  binding : Frame
  left : Token
  params : Frame
  right : Token
  openBrace : Token
  wrapper : Grammar.Stream
  context : Env
  code : Frame
  closeBrace : Token

namespace Form
def kind (d : Form) := goal d.async d.generator
def name (d : Form) := d.binding.node .BindingIdentifier
def parameters (d : Form) := d.params.node .FormalParameters
def block (d : Form) := d.code.node .FunctionBody
def bodyFrame (d : Form) : Frame :=
  if d.async || d.generator then ⟨d.wrapper,d.context,[d.block]⟩ else d.code
def body (d : Form) := d.bodyFrame.node (if d.generator then
    (GeneratorDefinitionAudit.Kind.mk d.async true).body
  else if d.async then .AsyncFunctionBody else .FunctionBody)
def args (d : Form) : List Node :=
  (if d.async then [.terminal d.start] else []) ++ [.terminal [d.keyword]] ++
  (if d.generator then [.terminal d.star] else []) ++
  [d.name,.terminal [d.left],d.parameters,.terminal [d.right],.terminal [d.openBrace],
    d.body,.terminal [d.closeBrace]]
def node (d : Form) := Node.production d.kind d.span d.env d.args
def Good (d : Form) : Prop :=
  Layout .FormalParameters d.params ∧ d.params.env .Yield = d.generator ∧ d.params.env .Await = d.async ∧
    d.code.env .Yield = d.generator ∧ d.code.env .Await = d.async
end Form

variable {c : Config} {k : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}
  {n y : Node} {s : Site} {r : Realm}

private theorem wrapped (d : Derivation c (productions c) ρ [.call .FunctionBody args] toks rest) :
    ∃ f : Frame, d.forest = [f.node .FunctionBody] ∧ f.env = bindArgs c ρ args := by
  cases d with
  | call _ _ _ _ last => cases last; exact ⟨⟨_,_,_⟩,rfl,rfl⟩

theorem raw (m : k ∈ kinds) (lic : Licensed c k ρ ts rest xs) (off : ρ .Default = false) :
    ∃ d : Form, Node.production k ts ρ xs = d.node ∧ d.Good := by
  obtain ⟨rule,mem,enabled,_,p,forest⟩ := lic
  generalize ts ++ rest = input at p forest
  rw [←forest]
  simp only [kinds,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · change _ ∈ rulesFunctionDeclaration at mem
    simp only [rulesFunctionDeclaration,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases p with | word _ p =>
      cases p with | call _ _ _ _ p =>
      cases p with | word _ p =>
      cases p with | call rp _ dp _ p =>
      cases p with | word _ p =>
      cases p with | word _ p =>
      cases p with | call rb _ db _ p =>
      cases p with | word _ p =>
      cases p
      exact ⟨⟨false,false,_,_,[],_,[],⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,[],ρ,⟨_,_,_⟩,_⟩,rfl,
        ParameterAudit.formals rp dp _,rfl,rfl,rfl,rfl⟩
    · exact False.elim (Bool.noConfusion (off.symm.trans (enabled .Default true (.head _))))
  · change _ ∈ rulesAsyncFunctionDeclaration at mem
    simp only [rulesAsyncFunctionDeclaration,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases p with | word _ p =>
      cases p with | noLT _ p =>
      cases p with | word _ p =>
      cases p with | call _ _ _ _ p =>
      cases p with | word _ p =>
      cases p with | call rp _ dp _ p =>
      cases p with | word _ p =>
      cases p with | word _ p =>
      cases p with | call rb _ db _ p =>
      cases p with | word _ p =>
      cases p
      change _ ∈ rulesAsyncFunctionBody at rb
      cases List.mem_singleton.mp rb
      obtain ⟨f,eq,env⟩ := wrapped db
      simp only [Derivation.forest,eq]
      exact ⟨⟨true,false,_,_,_,_,[],⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,f,_⟩,rfl,
        ParameterAudit.formals rp dp _,rfl,rfl,congrFun env _,congrFun env _⟩
    · exact False.elim (Bool.noConfusion (off.symm.trans (enabled .Default true (.head _))))
  · change _ ∈ rulesGeneratorDeclaration at mem
    simp only [rulesGeneratorDeclaration,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases p with | word _ p =>
      cases p with | word _ p =>
      cases p with | call _ _ _ _ p =>
      cases p with | word _ p =>
      cases p with | call rp _ dp _ p =>
      cases p with | word _ p =>
      cases p with | word _ p =>
      cases p with | call rb _ db _ p =>
      cases p with | word _ p =>
      cases p
      change _ ∈ rulesGeneratorBody at rb
      cases List.mem_singleton.mp rb
      obtain ⟨f,eq,env⟩ := wrapped db
      simp only [Derivation.forest,eq]
      exact ⟨⟨false,true,_,_,[],_,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,f,_⟩,rfl,
        ParameterAudit.formals rp dp _,rfl,rfl,congrFun env _,congrFun env _⟩
    · exact False.elim (Bool.noConfusion (off.symm.trans (enabled .Default true (.head _))))
  · change _ ∈ rulesAsyncGeneratorDeclaration at mem
    simp only [rulesAsyncGeneratorDeclaration,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · cases p with | word _ p =>
      cases p with | noLT _ p =>
      cases p with | word _ p =>
      cases p with | word _ p =>
      cases p with | call _ _ _ _ p =>
      cases p with | word _ p =>
      cases p with | call rp _ dp _ p =>
      cases p with | word _ p =>
      cases p with | word _ p =>
      cases p with | call rb _ db _ p =>
      cases p with | word _ p =>
      cases p
      change _ ∈ rulesAsyncGeneratorBody at rb
      cases List.mem_singleton.mp rb
      obtain ⟨f,eq,env⟩ := wrapped db
      simp only [Derivation.forest,eq]
      exact ⟨⟨true,true,_,_,_,_,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,f,_⟩,rfl,
        ParameterAudit.formals rp dp _,rfl,rfl,congrFun env _,congrFun env _⟩
    · exact False.elim (Bool.noConfusion (off.symm.trans (enabled .Default true (.head _))))
end Ecma262.Runtime.StatementAudit.Hoistable
