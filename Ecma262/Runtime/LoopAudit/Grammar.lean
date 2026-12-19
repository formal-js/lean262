module

public import Ecma262.Grammar.StatementErrors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open Grammar

/-- Direct child shapes, retaining punctuation. In the lexical case
the first semicolon belongs to LexicalDeclaration. -/
inductive Slot where
  | word (text : List Nat)
  | call (nt : NT)

def slot : Node → Slot
  | .terminal ts => .word (spelling ts)
  | .production nt .. | .token nt .. => .call nt

inductive Header where
  | expression (present : Bool)
  | variables
  | lexical

def optionalExpr (present : Bool) : List Slot :=
  if present then [.call .Expression] else []

def Header.slots : Header → List Slot
  | .expression flag => optionalExpr flag ++ [.word [59]]
  | .variables => [.word [118,97,114],.call .VariableDeclarationList,.word [59]]
  | .lexical => [.call .LexicalDeclaration]

def tailSlots (test inc : Bool) : List Slot :=
  optionalExpr test ++ [.word [59]] ++ optionalExpr inc ++ [.word [41],.call .Statement]

def forSlots (head : Header) (test inc : Bool) : List Slot :=
  [.word [102,111,114],.word [40]] ++ head.slots ++ tailSlots test inc

def whileSlots : List Slot :=
  [.word [119,104,105,108,101],.word [40],.call .Expression,.word [41],.call .Statement]

def doSlots : List Slot :=
  [.word [100,111],.call .Statement,.word [119,104,105,108,101],
    .word [40],.call .Expression,.word [41],.word [59]]

variable {cfg : Config} {params : List Argument} {ts rest : Stream} {ρ : Env}

private theorem optional {body : List Atom}
    (d : Derivation cfg (productions cfg) ρ (.opt (.call .Expression params) :: body) ts rest) :
    ∃ flag next, ∃ (tail : Derivation cfg (productions cfg) ρ body next rest),
      d.forest.map slot = optionalExpr flag ++ tail.forest.map slot := by
  cases d with
  | skip next => exact ⟨false,_,next,rfl⟩
  | take next =>
    cases next with
    | call _ _ _ _ more => exact ⟨true,_,more,rfl⟩

private theorem tailShape {bodyParams : List Argument}
    (d : Derivation cfg (productions cfg) ρ
      [.opt (.call .Expression params),.word [59],.opt (.call .Expression params),
       .word [41],.call .Statement bodyParams] ts rest) :
    ∃ test inc, d.forest.map slot = tailSlots test inc := by
  obtain ⟨test,_,mid,eq⟩ := optional d
  cases mid with
  | word semi after =>
    obtain ⟨inc,_,last,eq'⟩ := optional after
    cases last with
    | word close stmt =>
      cases stmt with
      | call _ _ _ _ done =>
        cases done
        exact ⟨test,inc,by simp [eq,Derivation.forest,slot,spelling,semi,eq',close,tailSlots]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem for_shape (d : Parse cfg .ForStatement params ts) :
    ∃ head test inc, (root d).children.map slot = forSlots head test inc := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change ∃ head test inc, sub.forest.map slot = forSlots head test inc
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesForStatement at rule
    simp only [rulesForStatement,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl|rfl
    all_goals cases sub
    all_goals rename_i kw second
    all_goals cases second
    all_goals rename_i lp head
    · cases head with
      | look _ optionalInit =>
        obtain ⟨present,_,sep,eq⟩ := optional optionalInit
        cases sep with
        | word semi tail =>
          obtain ⟨t,i,shape⟩ := tailShape tail
          exact ⟨.expression present,t,i,by simp [Derivation.forest,
            slot,spelling,kw,lp,eq,semi,shape,forSlots,Header.slots]⟩
    · cases head with
      | word var decl =>
        cases decl with
        | call _ _ _ _ sep =>
          cases sep with
          | word semi tail =>
            obtain ⟨t,i,shape⟩ := tailShape tail
            exact ⟨.variables,t,i,by simp [Derivation.forest,
              slot,spelling,kw,lp,var,semi,shape,forSlots,Header.slots]⟩
    · cases head with
      | call _ _ _ _ tail =>
        obtain ⟨t,i,shape⟩ := tailShape tail
        exact ⟨.lexical,t,i,by simp [Derivation.forest,
          slot,spelling,kw,lp,shape,forSlots,Header.slots]⟩

theorem while_shape (d : Parse cfg .WhileStatement params ts) :
    (root d).children.map slot = whileSlots := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change sub.forest.map slot = whileSlots
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesWhileStatement at rule
    simp only [rulesWhileStatement,List.mem_singleton] at rule
    cases rule
    cases sub with
    | word kw next =>
      cases next with
      | word lp test =>
        cases test with
        | call _ _ _ _ next =>
          cases next with
          | word rp body =>
            cases body with
            | call _ _ _ _ done =>
              cases done
              simp [Derivation.forest,slot,spelling,kw,lp,rp,whileSlots]

theorem do_shape (d : Parse cfg .DoWhileStatement params ts) :
    (root d).children.map slot = doSlots := by
  cases d with
  | call rule _ sub _ more =>
    cases more
    change sub.forest.map slot = doSlots
    generalize _ ++ [] = stream at sub
    change _ ∈ rulesDoWhileStatement at rule
    simp only [rulesDoWhileStatement,List.mem_singleton] at rule
    cases rule
    cases sub with
    | word kw stmt =>
      cases stmt with
      | call _ _ _ _ next =>
        cases next with
        | word loop next =>
          cases next with
          | word lp test =>
            cases test with
            | call _ _ _ _ next =>
              cases next with
              | word rp semi =>
                cases semi with
                | word endWord done =>
                  cases done
                  simp [Derivation.forest,slot,spelling,kw,loop,lp,rp,endWord,doSlots]

end Ecma262.Runtime.LoopAudit
