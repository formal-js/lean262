module

public import Ecma262.Runtime.ParameterAudit.Grammar

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar
open ParameterAudit (Frame Layout)

inductive Kind
  | declaration | expression | asyncDeclaration | asyncExpression

def Kind.goal : Kind → NT
  | .declaration => .FunctionDeclaration
  | .expression => .FunctionExpression
  | .asyncDeclaration => .AsyncFunctionDeclaration
  | .asyncExpression => .AsyncFunctionExpression

def Kind.decl : Kind → Bool
  | .declaration | .asyncDeclaration => true
  | _ => false

def Kind.async : Kind → Bool
  | .asyncDeclaration | .asyncExpression => true
  | _ => false

def Kind.code (k : Kind) : NT := if k.async then .AsyncFunctionBody else .FunctionBody

/-- Record the syntactic positions without stripping source spelling,
parentheses, or the distinct wrapper of an AsyncFunctionBody. -/
structure Definition (k : Kind) where
  span : Stream
  env : Env
  start : Stream
  keyword : Token
  id : Option Frame
  left : Token
  formals : Frame
  right : Token
  openBrace : Token
  code : Frame
  closeBrace : Token

variable {k : Kind} {cfg : Config}

def Definition.params (d : Definition k) := d.formals.node .FormalParameters
def Definition.body (d : Definition k) := d.code.node k.code

def Definition.children (d : Definition k) : List Node :=
  (if k.async then [.terminal d.start] else []) ++ [.terminal [d.keyword]] ++
  (d.id.toList.map fun f => f.node .BindingIdentifier) ++
  [.terminal [d.left],d.params,.terminal [d.right],.terminal [d.openBrace],d.body,
   .terminal [d.closeBrace]]

def Definition.node (d : Definition k) := Node.production k.goal d.span d.env d.children

structure Valid (d : Definition k) : Prop where
  formals : Layout .FormalParameters d.formals
  defaultOnly : k.decl = true → d.id = none → d.env .Default = true
  line : k.async = true → d.keyword.lineBefore = false
  yieldOff : d.formals.env .Yield = false
  await : d.formals.env .Await = k.async

def Form (k : Kind) (tree : Node) : Prop := ∃ d : Definition k, tree = d.node ∧ Valid d

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Invert the generated alternatives. The two declarations without
identifiers carry the grammar's Default guard. Both asynchronous
alternatives require the no-LineTerminator condition before function. -/
theorem generatedAt (k : Kind) {r : Rule} {ρ : Env} (rule : r ∈ productions cfg k.goal)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → ρ p = b)
    (sub : Derivation cfg (productions cfg) ρ r.rhs prefixStream tail) (ts : Stream) :
    Form k (.production k.goal ts ρ sub.forest) := by
    cases k
    · change _ ∈ rulesFunctionDeclaration at rule
      simp only [rulesFunctionDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
      rcases rule with rfl|rfl
      · cases sub with | word _ next => cases next with | call _ _ _ _ next =>
          cases next with | word _ next => cases next with | call rp _ dp _ next =>
            cases next with | word _ next => cases next with | word _ next =>
              cases next with | call _ _ _ _ next => cases next with | word _ z =>
                cases z
                exact ⟨⟨_,_,[],_,some ⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                  ParameterAudit.formals rp dp _,by simp,by simp [Kind.async],rfl,rfl⟩
      · cases sub with | word _ next => cases next with | word _ next =>
          cases next with | call rp _ dp _ next =>
            cases next with | word _ next => cases next with | word _ next =>
              cases next with | call _ _ _ _ next => cases next with | word _ z =>
                cases z
                exact ⟨⟨_,_,[],_,none,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                  ParameterAudit.formals rp dp _,fun _ _ => enabled .Default true (by simp),
                  by simp [Kind.async],rfl,rfl⟩
    · change _ ∈ rulesFunctionExpression at rule
      simp only [rulesFunctionExpression,List.mem_singleton] at rule
      cases rule
      cases sub with | word _ next =>
        cases next with
        | skip next =>
          cases next with | word _ next => cases next with | call rp _ dp _ next =>
            cases next with | word _ next => cases next with | word _ next =>
              cases next with | call _ _ _ _ next => cases next with | word _ z =>
                cases z
                exact ⟨⟨_,_,[],_,none,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                  ParameterAudit.formals rp dp _,by simp [Kind.decl],by simp [Kind.async],rfl,rfl⟩
        | take next =>
          cases next with | call _ _ _ _ next => cases next with | word _ next =>
            cases next with | call rp _ dp _ next =>
              cases next with | word _ next => cases next with | word _ next =>
                cases next with | call _ _ _ _ next => cases next with | word _ z =>
                  cases z
                  exact ⟨⟨_,_,[],_,some ⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                    ParameterAudit.formals rp dp _,by simp [Kind.decl],by simp [Kind.async],rfl,rfl⟩
    · change _ ∈ rulesAsyncFunctionDeclaration at rule
      simp only [rulesAsyncFunctionDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
      rcases rule with rfl|rfl
      · cases sub with | word _ next => cases next with | noLT line next =>
          cases next with | word _ next => cases next with | call _ _ _ _ next =>
            cases next with | word _ next => cases next with | call rp _ dp _ next =>
              cases next with | word _ next => cases next with | word _ next =>
                cases next with | call _ _ _ _ next => cases next with | word _ z =>
                  cases z
                  exact ⟨⟨_,_,_,_,some ⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                    ParameterAudit.formals rp dp _,by simp,fun _ => by simpa [sameLine] using line,rfl,rfl⟩
      · cases sub with | word _ next => cases next with | noLT line next =>
          cases next with | word _ next => cases next with | word _ next =>
            cases next with | call rp _ dp _ next =>
              cases next with | word _ next => cases next with | word _ next =>
                cases next with | call _ _ _ _ next => cases next with | word _ z =>
                  cases z
                  exact ⟨⟨_,_,_,_,none,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                    ParameterAudit.formals rp dp _,fun _ _ => enabled .Default true (by simp),
                    fun _ => by simpa [sameLine] using line,rfl,rfl⟩
    · change _ ∈ rulesAsyncFunctionExpression at rule
      simp only [rulesAsyncFunctionExpression,List.mem_singleton] at rule
      cases rule
      cases sub with | word _ next => cases next with | noLT line next =>
        cases next with | word _ next =>
          cases next with
          | skip next =>
            cases next with | word _ next => cases next with | call rp _ dp _ next =>
              cases next with | word _ next => cases next with | word _ next =>
                cases next with | call _ _ _ _ next => cases next with | word _ z =>
                  cases z
                  exact ⟨⟨_,_,_,_,none,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                    ParameterAudit.formals rp dp _,by simp [Kind.decl],
                    fun _ => by simpa [sameLine] using line,rfl,rfl⟩
          | take next =>
            cases next with | call _ _ _ _ next => cases next with | word _ next =>
              cases next with | call rp _ dp _ next =>
                cases next with | word _ next => cases next with | word _ next =>
                  cases next with | call _ _ _ _ next => cases next with | word _ z =>
                    cases z
                    exact ⟨⟨_,_,_,_,some ⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,
                      ParameterAudit.formals rp dp _,by simp [Kind.decl],
                      fun _ => by simpa [sameLine] using line,rfl,rfl⟩

theorem generated (k : Kind) (d : Parse cfg k.goal args ts) : Form k (root d) := by
  cases d with
  | call rule enabled sub _ z =>
    cases z
    exact generatedAt k rule enabled sub _

end Ecma262.Runtime.FunctionDefinitionAudit
