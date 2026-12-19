module

public import Ecma262.Grammar.Refinement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar

/-- The three fields of a production node other than its nonterminal.
Keeping the original span and environment matters for escaped identifiers,
supplemental parsing, and templates in initializers. -/
structure Frame where
  span : Stream
  env : Env
  children : List Node

def Frame.node (f : Frame) (nt : NT) := Node.production nt f.span f.env f.children

inductive Element : Frame → Prop
  | named (id : Frame) : Element ⟨ts,ρ,[.production .SingleNameBinding a σ [id.node .BindingIdentifier]]⟩
  | defaultName (id init : Frame) : Element ⟨ts,ρ,[.production .SingleNameBinding a σ
      [id.node .BindingIdentifier,init.node .Initializer]]⟩
  | pattern (p : Frame) : Element ⟨ts,ρ,[p.node .BindingPattern]⟩
  | defaultPattern (p init : Frame) : Element ⟨ts,ρ,[p.node .BindingPattern,init.node .Initializer]⟩

inductive Rest : Frame → Prop
  | named (id : Frame) (dots : spelling e = [46,46,46]) :
      Rest ⟨ts,ρ,[.terminal e,id.node .BindingIdentifier]⟩
  | pattern (p : Frame) (dots : spelling e = [46,46,46]) :
      Rest ⟨ts,ρ,[.terminal e,p.node .BindingPattern]⟩

/-- Left recursion and trailing punctuation survive in this view.
Arrow parameters use the supplemental grammar, after refinement. -/
inductive Layout : NT → Frame → Prop
  | formal (elem : Element e) : Layout .FormalParameter ⟨ts,ρ,[e.node .BindingElement]⟩
  | rest (binding : Rest e) : Layout .FunctionRestParameter ⟨ts,ρ,[e.node .BindingRestElement]⟩
  | first (item : Layout .FormalParameter x) :
      Layout .FormalParameterList ⟨ts,ρ,[x.node .FormalParameter]⟩
  | more (list : Layout .FormalParameterList xs) (comma : spelling c = [44])
      (item : Layout .FormalParameter x) :
      Layout .FormalParameterList ⟨ts,ρ,[xs.node .FormalParameterList,.terminal c,x.node .FormalParameter]⟩
  | empty : Layout .FormalParameters ⟨ts,ρ,[]⟩
  | onlyRest (item : Layout .FunctionRestParameter x) :
      Layout .FormalParameters ⟨ts,ρ,[x.node .FunctionRestParameter]⟩
  | plain (list : Layout .FormalParameterList xs) :
      Layout .FormalParameters ⟨ts,ρ,[xs.node .FormalParameterList]⟩
  | trailing (list : Layout .FormalParameterList xs) (comma : spelling c = [44]) :
      Layout .FormalParameters ⟨ts,ρ,[xs.node .FormalParameterList,.terminal c]⟩
  | withRest (list : Layout .FormalParameterList xs) (comma : spelling c = [44])
      (item : Layout .FunctionRestParameter x) :
      Layout .FormalParameters ⟨ts,ρ,[xs.node .FormalParameterList,.terminal c,x.node .FunctionRestParameter]⟩
  | unique (params : Layout .FormalParameters xs) :
      Layout .UniqueFormalParameters ⟨ts,ρ,[xs.node .FormalParameters]⟩
  | setter (item : Layout .FormalParameter x) :
      Layout .PropertySetParameterList ⟨ts,ρ,[x.node .FormalParameter]⟩
  | parens (left : spelling l = [40]) (params : Layout .UniqueFormalParameters xs)
      (right : spelling u = [41]) :
      Layout .ArrowFormalParameters ⟨ts,ρ,[.terminal l,xs.node .UniqueFormalParameters,.terminal u]⟩
  | arrow (params : Layout .ArrowFormalParameters xs) :
      Layout .ArrowParameters ⟨ts,ρ,[xs.node .ArrowFormalParameters]⟩
  | direct (id : Frame) : Layout .ArrowParameters ⟨ts,ρ,[id.node .BindingIdentifier]⟩
  | asyncId (id : Frame) : Layout .AsyncArrowBindingIdentifier ⟨ts,ρ,[id.node .BindingIdentifier]⟩
  | asyncHead (kw : spelling w = [97,115,121,110,99]) (params : Layout .ArrowFormalParameters xs) :
      Layout .AsyncArrowHead ⟨ts,ρ,[.terminal w,xs.node .ArrowFormalParameters]⟩

variable {cfg : Config} {ρ : Env} {ts tail : Stream} {r : Rule} {nt : NT}

private theorem single (name : r ∈ productions cfg .SingleNameBinding)
    (sub : Derivation cfg (productions cfg) ρ r.rhs ts tail) (a span : Stream) (env : Env) :
    Element ⟨span,env,[.production .SingleNameBinding a ρ sub.forest]⟩ := by
  change _ ∈ rulesSingleNameBinding at name
  simp only [rulesSingleNameBinding,List.mem_singleton] at name
  cases name
  cases sub with
  | call _ _ _ _ opt =>
    cases opt with
    | skip z => cases z; exact .named ⟨_,_,_⟩
    | take i =>
      cases i with
      | call _ _ _ _ z => cases z; exact .defaultName ⟨_,_,_⟩ ⟨_,_,_⟩

private theorem generated_element (rule : r ∈ productions cfg .BindingElement)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Element ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesBindingElement at rule
  simp only [rulesBindingElement,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases d with
    | call name _ sub _ done =>
      cases done
      exact single name sub _ _ _
  · cases d with
    | call _ _ _ _ opt =>
      cases opt with
      | skip z => cases z; exact .pattern ⟨_,_,_⟩
      | take i =>
        cases i with
        | call _ _ _ _ z => cases z; exact .defaultPattern ⟨_,_,_⟩ ⟨_,_,_⟩

private theorem generated_rest (rule : r ∈ productions cfg .BindingRestElement)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Rest ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesBindingRestElement at rule
  simp only [rulesBindingRestElement,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  all_goals
    cases d
    rename_i dots next
    cases next
    rename_i z
    cases z
  · exact .named ⟨_,_,_⟩ (by simp [spelling,dots])
  · exact .pattern ⟨_,_,_⟩ (by simp [spelling,dots])

private theorem formal (rule : r ∈ productions cfg .FormalParameter)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .FormalParameter ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesFormalParameter at rule
  simp only [rulesFormalParameter,List.mem_singleton] at rule
  cases rule
  cases d with
  | call elem _ sub _ done => cases done; exact .formal (generated_element elem sub _)

private theorem rest (rule : r ∈ productions cfg .FunctionRestParameter)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .FunctionRestParameter ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesFunctionRestParameter at rule
  simp only [rulesFunctionRestParameter,List.mem_singleton] at rule
  cases rule
  cases d with
  | call elem _ sub _ done => cases done; exact .rest (generated_rest elem sub _)

private theorem generated_list (rule : r ∈ productions cfg .FormalParameterList)
    (d : Derivation cfg (productions cfg) ρ atoms ts tail) (eq : atoms = r.rhs) (span : Stream) :
    Layout .FormalParameterList ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesFormalParameterList at rule
  induction d generalizing r span
  all_goals simp only [rulesFormalParameterList,List.mem_cons,List.not_mem_nil,or_false] at rule
  case call rl _ sub _ next ih _ =>
    rcases rule with rfl|rfl <;> cases eq
    · cases next
      exact .first (formal rl sub _)
    · cases next with
      | word comma last =>
        cases last with
        | call fo _ body _ z =>
          cases z
          exact .more (ih rfl _ rl) (by simp [spelling,comma]) (formal fo body _)
  all_goals rcases rule with rfl|rfl <;> cases eq

theorem formals (rule : r ∈ productions cfg .FormalParameters)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .FormalParameters ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesFormalParameters at rule
  simp only [rulesFormalParameters,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl|rfl|rfl
  · cases d; exact .empty
  all_goals cases d; rename_i rl _ sub next
  · cases next; exact .onlyRest (rest rl sub _)
  · cases next; exact .plain (generated_list rl sub rfl _)
  · cases next with
    | word c z => cases z; exact .trailing (generated_list rl sub rfl _) (by simp [spelling,c])
  · cases next with
    | word c last =>
      cases last with
      | call re _ body _ z =>
        cases z
        exact .withRest (generated_list rl sub rfl _) (by simp [spelling,c]) (rest re body _)

theorem unique (rule : r ∈ productions cfg .UniqueFormalParameters)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .UniqueFormalParameters ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesUniqueFormalParameters at rule
  simp only [rulesUniqueFormalParameters,List.mem_singleton] at rule
  cases rule
  cases d with
  | call rl _ sub _ z => cases z; exact .unique (formals rl sub _)

private theorem parens (rule : r ∈ productions cfg .ArrowFormalParameters)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .ArrowFormalParameters ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesArrowFormalParameters at rule
  simp only [rulesArrowFormalParameters,List.mem_singleton] at rule
  cases rule
  cases d with
  | word l more =>
    cases more with
    | call rl _ sub _ last =>
      cases last with
      | word u z =>
        cases z
        exact .parens (by simp [spelling,l]) (unique rl sub _) (by simp [spelling,u])

private theorem asyncHead (rule : r ∈ productions cfg .AsyncArrowHead)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .AsyncArrowHead ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesAsyncArrowHead at rule
  simp only [rulesAsyncArrowHead,List.mem_singleton] at rule
  cases rule
  cases d with
  | word w more =>
    cases more with
    | noLT _ next =>
      cases next with
      | call rl _ sub _ z =>
        cases z
        exact .asyncHead (by simp [spelling,w]) (parens rl sub _)

theorem setter (rule : r ∈ productions cfg .PropertySetParameterList)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .PropertySetParameterList ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesPropertySetParameterList at rule
  simp only [rulesPropertySetParameterList,List.mem_singleton] at rule
  cases rule
  cases d with
  | call rl _ sub _ z => cases z; exact .setter (formal rl sub _)

private theorem asyncId (rule : r ∈ productions cfg .AsyncArrowBindingIdentifier)
    (d : Derivation cfg (productions cfg) ρ r.rhs ts tail) (span : Stream) :
    Layout .AsyncArrowBindingIdentifier ⟨span,ρ,d.forest⟩ := by
  change _ ∈ rulesAsyncArrowBindingIdentifier at rule
  simp only [rulesAsyncArrowBindingIdentifier,List.mem_singleton] at rule
  cases rule
  cases d with
  | call _ _ _ _ z => cases z; exact .asyncId ⟨_,_,_⟩

def roots : List NT :=
  [.FormalParameter,.FunctionRestParameter,.FormalParameterList,.FormalParameters,
   .UniqueFormalParameters,.PropertySetParameterList,.ArrowFormalParameters,
   .AsyncArrowBindingIdentifier,.AsyncArrowHead]

def Form (nt : NT) (node : Node) : Prop := ∃ f, node = f.node nt ∧ Layout nt f

theorem generated (d : Parse cfg nt params ts) (goal : nt ∈ roots) : Form nt (root d) := by
  cases d with
  | call rule _ sub _ done =>
    cases done
    refine ⟨⟨_,_,sub.forest⟩,rfl,?_⟩
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at goal
    rcases goal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact formal rule sub _
    · exact rest rule sub _
    · exact generated_list rule sub rfl _
    · exact formals rule sub _
    · exact unique rule sub _
    · exact setter rule sub _
    · exact parens rule sub _
    · exact asyncId rule sub _
    · exact asyncHead rule sub _

private theorem singleton {args : List Argument}
    (d : Derivation cfg (productions cfg) ρ [.call nt args] ts tail) :
    ∃ f : Frame, d.forest = [f.node nt] := by
  cases d with
  | call _ _ _ _ z => cases z; exact ⟨⟨_,_,_⟩,rfl⟩

theorem arrow_cases (d : Parse cfg .ArrowParameters params ts) :
    Form .ArrowParameters (root d) ∨
    ∃ env cover, (root d) = .production .ArrowParameters ts env [cover] ∧
      cover.symbol = some .CoverParenthesizedExpressionAndArrowParameterList := by
  cases d with
  | call rule _ sub _ done =>
    cases done
    change _ ∈ rulesArrowParameters at rule
    simp only [rulesArrowParameters,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · obtain ⟨id,eq⟩ := singleton sub
      exact .inl ⟨⟨_,_,sub.forest⟩,rfl,by rw [eq]; exact .direct id⟩
    · obtain ⟨cover,eq⟩ := singleton sub
      refine .inr ⟨bindArgs cfg (fun _ => false) params,cover.node .CoverParenthesizedExpressionAndArrowParameterList,?_,rfl⟩
      change Node.production .ArrowParameters _ _ sub.forest = _
      rw [eq]

end Ecma262.Runtime.ParameterAudit
