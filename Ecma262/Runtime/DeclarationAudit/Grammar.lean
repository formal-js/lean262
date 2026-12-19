module

public import Ecma262.Grammar.StatementErrors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar

def params : List Argument := [.pass .In,.pass .Yield,.pass .Await]
def bindingParams := params ++ [.pass .Pattern]
def idParams : List Argument := [.pass .Yield,.pass .Await]

private def rule (body : List Atom) : Rule := ⟨[],body,.always⟩
private def listRules (list item : NT) (args : List Argument) : List Rule :=
  [rule [.call item args],rule [.call list args,.word [44],.call item args]]

def idRule : Rule := rule [.call .BindingIdentifier idParams,.opt (.call .Initializer params)]

def patternBody : List Atom := [.call .BindingPattern idParams,.call .Initializer params]

def usingWord := [117,115,105,110,103]
def awaitWord := [97,119,97,105,116]
def varWord := [118,97,114]
def letWord := [108,101,116]
def constWord := [99,111,110,115,116]

theorem declaration_rules (c : Config) :
    productions c .LexicalDeclaration =
      [rule [.call .LetOrConst [],.call .BindingList (params ++ [.on .Pattern]),.word [59]],
       rule [.call .UsingDeclaration params],
       ⟨[(.Await,true)],[.call .AwaitUsingDeclaration [.pass .In,.pass .Yield]],.always⟩] ∧
    productions c .LetOrConst = [rule [.word letWord],rule [.word constWord]] ∧
    productions c .UsingDeclaration =
      [rule [.word usingWord,.noLT,.call .BindingList (params ++ [.off .Pattern]),.word [59]]] ∧
    productions c .AwaitUsingDeclaration =
      [rule [.call .CoverAwaitExpressionAndAwaitUsingDeclarationHead [.pass .Yield],.noLT,
        .call .BindingList [.pass .In,.pass .Yield,.on .Await,.off .Pattern],.word [59]]] ∧
    productions c .AwaitUsingDeclarationHead = [rule [.word awaitWord,.noLT,.word usingWord]] ∧
    productions c .BindingList = listRules .BindingList .LexicalBinding bindingParams ∧
    productions c .LexicalBinding = [idRule,⟨[(.Pattern,true)],patternBody,.always⟩] ∧
    productions c .Initializer = [rule [.word [61],.call .AssignmentExpression params]] ∧
    productions c .VariableStatement =
      [rule [.word varWord,.call .VariableDeclarationList [.on .In,.pass .Yield,.pass .Await],
        .word [59]]] ∧
    productions c .VariableDeclarationList =
      listRules .VariableDeclarationList .VariableDeclaration params ∧
    productions c .VariableDeclaration = [idRule,rule patternBody] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {c : Config} {ρ : Env} {ts rest : Stream}

private theorem head_body (d : Derivation c (productions c) ρ
    [.word awaitWord,.noLT,.word usingWord] ts []) :
    ∃ a u : Token, ts = [a,u] ∧ a.text.map Fin.val = awaitWord ∧
      u.text.map Fin.val = usingWord ∧ sameLine [u] ∧ d.forest = [.terminal [a],.terminal [u]] := by
  cases d with
  | word a sub =>
    cases sub with
    | noLT line sub =>
      cases sub with
      | word u sub =>
        cases sub
        exact ⟨_,_,rfl,a,u,line,rfl⟩

/-- The two restrictions on line terminators have separate locations.
This one belongs to the supplemental parse of the head. -/
theorem await_head (d : Parse c .AwaitUsingDeclarationHead [] ts) :
    ∃ a u : Token, ts = [a,u] ∧ a.text.map Fin.val = awaitWord ∧
      u.text.map Fin.val = usingWord ∧ sameLine [u] ∧
      root d = .production .AwaitUsingDeclarationHead ts
        (bindArgs c (fun _ => false) []) [.terminal [a],.terminal [u]] := by
  cases d with
  | call rule _ sub _ tail =>
    cases tail
    rw [(declaration_rules c).2.2.2.2.1] at rule
    cases List.mem_singleton.mp rule
    obtain ⟨a,u,span,first,last,line,forest⟩ := head_body sub
    exact ⟨a,u,span,first,last,line,by rw [root]; congr 1⟩

/-- In either using form, every lexical binding inherits ~Pattern,
including in arbitrarily long left-recursive binding lists. -/
theorem binding_flags (c : Config) (ρ : Env) :
    bindArgs c ρ (params ++ [.off .Pattern]) .Pattern = false ∧
    bindArgs c ρ [.pass .In,.pass .Yield,.on .Await,.off .Pattern] .Pattern = false ∧
    bindArgs c ρ [.pass .In,.pass .Yield,.on .Await,.off .Pattern] .Await = true ∧
    bindArgs c ρ (params ++ [.on .Pattern]) .Pattern = true ∧
    bindArgs c ρ bindingParams .Pattern = ρ .Pattern :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def identifiersOnly (tree : Node) :=
  tree.fold fun node below =>
    match node with
    | .production .BindingList .. => below.all id
    | .production .LexicalBinding _ _ (.production .BindingIdentifier .. :: _) => true
    | .production .LexicalBinding .. => false
    | _ => true

private theorem single_identifier {body : List Atom}
    (d : Derivation c (productions c) ρ (.call .BindingIdentifier idParams :: body) ts rest)
    (span : Stream) :
    identifiersOnly (.production .LexicalBinding span ρ d.forest) = true := by
  cases d <;> rfl

private inductive ListPart : List Atom → Prop
  | empty : ListPart []
  | last : ListPart [.call .LexicalBinding bindingParams]
  | comma : ListPart [.word [44],.call .LexicalBinding bindingParams]
  | more : ListPart [.call .BindingList bindingParams,.word [44],.call .LexicalBinding bindingParams]

private theorem list_all (ns : List Node) :
    identifiersOnly (.production .BindingList ts ρ ns) = ns.all identifiersOnly := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    change (identifiersOnly n && identifiersOnly (.production .BindingList ts ρ ns)) = _
    rw [ih,List.all_cons]

private theorem no_pattern {body : List Atom} (d : Derivation c (productions c) ρ body ts rest)
    (part : ListPart body) (off : ρ .Pattern = false) :
    d.forest.all identifiersOnly = true := by
  induction d <;> cases part
  case done => rfl
  case word next ih => exact ih .last off
  case call.last _ rule enabled sub _ tail _ =>
    rw [(declaration_rules c).2.2.2.2.2.2.1] at rule
    rcases List.mem_cons.mp rule with eq|eq
    · cases eq
      cases tail
      exact Bool.and_eq_true_iff.mpr ⟨single_identifier sub _,rfl⟩
    · cases List.mem_singleton.mp eq
      have on := enabled .Pattern true (List.Mem.head _)
      exact absurd ((binding_flags c _).2.2.2.2.symm.trans on) (by simp [off])
  case call.more _ rule _ sub subIH tail tailIH =>
    rw [(declaration_rules c).2.2.2.2.2.1] at rule
    have rest := tailIH .comma off
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,rest⟩
    rw [list_all]
    rcases List.mem_cons.mp rule with eq|eq
    · cases eq
      exact subIH .last off
    · cases List.mem_singleton.mp eq
      exact subIH .more off

theorem binding_list_identifiers {r : Rule} (member : r ∈ productions c .BindingList)
    (d : Derivation c (productions c) ρ r.rhs (ts ++ rest) rest) (off : ρ .Pattern = false) :
    identifiersOnly (.production .BindingList ts ρ d.forest) = true := by
  rw [list_all]
  refine no_pattern d ?_ off
  rw [(declaration_rules c).2.2.2.2.2.1] at member
  rcases List.mem_cons.mp member with eq|eq
  · cases eq; exact .last
  · cases List.mem_singleton.mp eq
    exact .more

end Ecma262.Runtime.DeclarationAudit
