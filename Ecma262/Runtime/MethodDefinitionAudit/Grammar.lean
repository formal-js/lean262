module

public import Ecma262.Runtime.ParameterAudit.Grammar
public import Ecma262.Runtime.Methods

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MethodDefinitionAudit
open Grammar
open ParameterAudit (Frame)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

inductive Kind where
  | ordinary | getter | setter | asynchronous | generator | asyncGenerator
  deriving DecidableEq

def Kind.bodyTag : Kind → NT
  | .generator => .GeneratorBody
  | .asyncGenerator => .AsyncGeneratorBody
  | .asynchronous => .AsyncFunctionBody
  | _ => .FunctionBody

def Kind.parameterTag : Kind → NT
  | .getter => .FormalParameters
  | .setter => .PropertySetParameterList
  | _ => .UniqueFormalParameters

def Kind.asyncMode : Kind → Bool
  | .asynchronous | .asyncGenerator => true
  | _ => false

def Kind.standard : Kind → Option MethodKind
  | .ordinary => some .ordinary
  | .getter => some .getter
  | .setter => some .setter
  | .asynchronous => some .asynchronous
  | _ => none

def Kind.nested : Kind → Bool
  | .ordinary | .getter | .setter => false
  | _ => true

structure Parts where
  name : Frame
  formal : Frame
  body : Frame

def Parts.key (p : Parts) := p.name.node .ClassElementName
def Parts.params (p : Parts) (k : Kind) := p.formal.node k.parameterTag
def Parts.code (p : Parts) (k : Kind) := p.body.node k.bodyTag

def empty : Frame := ⟨[],fun _ => false,[]⟩

/-- Each layout keeps the exact child spans and environments. The getter
has no parameter child, so supply the empty formal list of DefineMethod. -/
inductive Layout : Kind → Node → Parts → Prop
  | ordinary (key ps body : Frame) :
    Layout .ordinary (.production .MethodDefinition ts ρ
      [key.node .ClassElementName,.terminal a,ps.node .UniqueFormalParameters,
       .terminal b,.terminal c,body.node .FunctionBody,.terminal d]) ⟨key,ps,body⟩
  | getter (key body : Frame) (kw : spelling w = [103,101,116]) :
    Layout .getter (.production .MethodDefinition ts ρ
      [.terminal w,key.node .ClassElementName,.terminal a,.terminal b,.terminal c,
       body.node .FunctionBody,.terminal d]) ⟨key,empty,body⟩
  | setter (key ps body : Frame) (kw : spelling w = [115,101,116]) :
    Layout .setter (.production .MethodDefinition ts ρ
      [.terminal w,key.node .ClassElementName,.terminal a,ps.node .PropertySetParameterList,
       .terminal b,.terminal c,body.node .FunctionBody,.terminal d]) ⟨key,ps,body⟩
  | asynchronous (key ps body : Frame) :
    Layout .asynchronous (.production .AsyncMethod ts ρ
      [.terminal w,key.node .ClassElementName,.terminal a,ps.node .UniqueFormalParameters,
       .terminal b,.terminal c,body.node .AsyncFunctionBody,.terminal d]) ⟨key,ps,body⟩
  | generator (key ps body : Frame) :
    Layout .generator (.production .GeneratorMethod ts ρ
      [.terminal w,key.node .ClassElementName,.terminal a,ps.node .UniqueFormalParameters,
       .terminal b,.terminal c,body.node .GeneratorBody,.terminal d]) ⟨key,ps,body⟩
  | asyncGenerator (key ps body : Frame) :
    Layout .asyncGenerator (.production .AsyncGeneratorMethod ts ρ
      [.terminal w,.terminal star,key.node .ClassElementName,.terminal a,ps.node .UniqueFormalParameters,
       .terminal b,.terminal c,body.node .AsyncGeneratorBody,.terminal d]) ⟨key,ps,body⟩

inductive Definition : Kind → Node → Node → Parts → Prop
  | direct (flat : k.nested = false) (layout : Layout k n p) : Definition k n n p
  | wrapped (nested : k.nested = true) (layout : Layout k n p) :
    Definition k (.production .MethodDefinition ts ρ [n]) n p

inductive Name : Frame → Prop
  | property (prop : Frame) : Name ⟨ts,ρ,[prop.node .PropertyName]⟩
  | privateId : Name ⟨ts,ρ,[.token .PrivateIdentifier t xs]⟩

variable {cfg : Config} {ρ : Env} {ts tail : Stream} {r : Rule}

private theorem generated_name (rule : r ∈ productions cfg .ClassElementName)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Name ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesClassElementName at rule
  simp only [rulesClassElementName,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d with | call _ _ _ _ z => cases z; exact .property ⟨_,_,_⟩
  · cases d with | token _ z => cases z; exact .privateId

def Operands (k : Kind) (p : Parts) : Prop :=
  Name p.name ∧ ParameterAudit.Layout k.parameterTag p.formal

def Form (node : Node) : Prop :=
  ∃ k core p, Definition k node core p ∧ Operands k p

theorem method_generated (rule : r ∈ productions cfg .MethodDefinition)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Form (.production .MethodDefinition span ρ d.forest) := by
  change _ ∈ rulesMethodDefinition at rule
  simp only [rulesMethodDefinition,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl|rfl|rfl|rfl
  · cases d; rename_i key _ name t
    cases t; rename_i t
    cases t; rename_i params _ ps t
    cases t; rename_i t; cases t; rename_i t; cases t; rename_i t; cases t; rename_i z; cases z
    exact ⟨.ordinary,_,_,.direct rfl (.ordinary ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩),
      generated_name key name _,Ecma262.Runtime.ParameterAudit.unique params ps _⟩
  · cases d; rename_i rule _ nested z; cases z
    change _ ∈ rulesGeneratorMethod at rule
    cases List.mem_singleton.mp rule
    simp only [Derivation.forest]
    generalize (_ : Stream) ++ tail = stream at nested
    cases nested; rename_i t
    cases t; rename_i key _ name t
    cases t; rename_i t
    cases t; rename_i params _ ps t
    cases t; rename_i t; cases t; rename_i t; cases t; rename_i t; cases t; rename_i z; cases z
    exact ⟨.generator,_,_,.wrapped rfl (.generator ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩),
      generated_name key name _,Ecma262.Runtime.ParameterAudit.unique params ps _⟩
  · cases d; rename_i rule _ nested z; cases z
    change _ ∈ rulesAsyncMethod at rule
    cases List.mem_singleton.mp rule
    simp only [Derivation.forest]
    generalize (_ : Stream) ++ tail = stream at nested
    cases nested; rename_i t; cases t; rename_i t
    cases t; rename_i key _ name _ t
    cases t; rename_i t
    cases t; rename_i params _ ps _ t
    cases t; rename_i t; cases t; rename_i t; cases t; rename_i t; cases t; rename_i z; cases z
    exact ⟨.asynchronous,_,_,.wrapped rfl (.asynchronous ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩),
      generated_name key name _,Ecma262.Runtime.ParameterAudit.unique params ps _⟩
  · cases d; rename_i rule _ nested z; cases z
    change _ ∈ rulesAsyncGeneratorMethod at rule
    cases List.mem_singleton.mp rule
    simp only [Derivation.forest]
    generalize (_ : Stream) ++ tail = stream at nested
    cases nested; rename_i t; cases t; rename_i t; cases t; rename_i t
    cases t; rename_i key _ name _ t
    cases t; rename_i t
    cases t; rename_i params _ ps _ t
    cases t; rename_i t; cases t; rename_i t; cases t; rename_i t; cases t; rename_i z; cases z
    exact ⟨.asyncGenerator,_,_,.wrapped rfl (.asyncGenerator ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩),
      generated_name key name _,Ecma262.Runtime.ParameterAudit.unique params ps _⟩
  · cases d; rename_i kw t
    cases t; rename_i key _ name t
    cases t; rename_i t; cases t; rename_i t; cases t; rename_i t
    cases t; rename_i t; cases t; rename_i z; cases z
    exact ⟨.getter,_,_,.direct rfl (.getter ⟨_,_,_⟩ ⟨_,_,_⟩ (by simp [spelling,kw])),
      generated_name key name _,.empty⟩
  · cases d; rename_i kw t
    cases t; rename_i key _ name t
    cases t; rename_i t
    cases t; rename_i params _ ps t
    cases t; rename_i t; cases t; rename_i t; cases t; rename_i t; cases t; rename_i z; cases z
    exact ⟨.setter,_,_,.direct rfl (.setter ⟨_,_,_⟩ ⟨_,_,_⟩ ⟨_,_,_⟩ (by simp [spelling,kw])),
      generated_name key name _,Ecma262.Runtime.ParameterAudit.setter params ps _⟩

theorem generated (d : Parse cfg .MethodDefinition args ts) : Form (root d) := by
  cases d with
  | call rule _ sub _ done => cases done; exact method_generated rule sub _

end Ecma262.Runtime.MethodDefinitionAudit
