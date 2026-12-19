module

public import Ecma262.Runtime.LoopAudit.Grammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open Grammar
open LoopAudit (Slot slot)

inductive Mode where
  | keys
  | values
  | asyncValues
  deriving DecidableEq

inductive Origin where
  | assignment
  | variable
  | lexical

def Mode.opening : Mode → List (List Nat)
  | .asyncValues => [[97,119,97,105,116],[40]]
  | _ => [[40]]

def Mode.operator : Mode → List Nat
  | .keys => [105,110]
  | _ => [111,102]

def Mode.rhs : Mode → NT
  | .keys => .Expression
  | _ => .AssignmentExpression

def Origin.slots : Origin → List Slot
  | .assignment => [.call .LeftHandSideExpression]
  | .variable => [.word [118,97,114],.call .ForBinding]
  | .lexical => [.call .ForDeclaration]

def slots (mode : Mode) (form : Origin) : List Slot :=
  .word [102,111,114] :: (mode.opening.map Slot.word ++ form.slots ++
    [.word mode.operator,.call mode.rhs,.word [41],.call .Statement])

def initialized : List Slot :=
  [.word [102,111,114],.word [40],.word [118,97,114],.call .BindingIdentifier,
    .call .Initializer,.word [105,110],.call .Expression,.word [41],.call .Statement]

private def fixed : Atom → Bool
  | .word _ | .call .. | .look .. | .noLT => true
  | _ => false

private def expected : Atom → List Slot
  | .word text => [.word text]
  | .call nt _ => [.call nt]
  | _ => []

variable {cfg : Config} {params : List Argument} {ts rest : Stream} {ρ : Env}

private theorem shape {atoms : List Atom} (d : Derivation cfg (productions cfg) ρ atoms ts rest)
    (fixedRule : atoms.all fixed = true) : d.forest.map slot = atoms.flatMap expected := by
  induction d <;> simp only [List.all_nil,List.all_cons,fixed,Bool.true_and,Bool.false_and,Bool.false_eq_true] at fixedRule
  case word h _ ih => simp [Derivation.forest,expected,slot,spelling,h,ih fixedRule]
  all_goals simp [Derivation.forest,slot,expected, *]

def flags (cfg : Config) (params : List Argument) := bindArgs cfg (fun _ => false) params

/-- Inversion of the nine standard productions and the optional Annex B
production. An asynchronous parse necessarily had Await enabled. -/
theorem loop_shape (d : Parse cfg .ForInOfStatement params ts) :
    (∃ mode form, (root d).children.map slot = slots mode form ∧
      (mode = .asyncValues → flags cfg params .Await = true)) ∨
    (cfg.annexB = true ∧ cfg.strict = false ∧ (root d).children.map slot = initialized) := by
  cases d with
  | call rule enabled sub _ more =>
    cases more
    simp only [root,Node.children]
    change _ ∈ rulesForInOfStatement ++ (if cfg.annexB && !cfg.strict then rulesForInOfStatement_B
      else []) at rule
    rcases List.mem_append.mp rule with standard|annex
    · simp only [rulesForInOfStatement,List.mem_cons,List.not_mem_nil,or_false] at standard
      rcases standard with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact .inl ⟨.keys,.assignment,shape sub rfl,by simp⟩
      · exact .inl ⟨.keys,.variable,shape sub rfl,by simp⟩
      · exact .inl ⟨.keys,.lexical,shape sub rfl,by simp⟩
      · exact .inl ⟨.values,.assignment,shape sub rfl,by simp⟩
      · exact .inl ⟨.values,.variable,shape sub rfl,by simp⟩
      · exact .inl ⟨.values,.lexical,shape sub rfl,by simp⟩
      · exact .inl ⟨.asyncValues,.assignment,shape sub rfl,fun _ => enabled .Await true (by simp)⟩
      · exact .inl ⟨.asyncValues,.variable,shape sub rfl,fun _ => enabled .Await true (by simp)⟩
      · exact .inl ⟨.asyncValues,.lexical,shape sub rfl,fun _ => enabled .Await true (by simp)⟩
    · split at annex
      · next yes =>
        simp only [rulesForInOfStatement_B,List.mem_singleton] at annex
        cases annex
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at yes
        exact .inr ⟨yes.1,yes.2,shape sub rfl⟩
      · contradiction

theorem binding_shape (d : Parse cfg .ForBinding params ts) :
    (root d).children.map slot = [.call .BindingIdentifier] ∨
      flags cfg params .Pattern = true ∧ (root d).children.map slot = [.call .BindingPattern] := by
  cases d with
  | call rule enabled sub _ more =>
    cases more
    change _ ∈ rulesForBinding at rule
    simp only [rulesForBinding,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · exact .inl (shape sub rfl)
    · exact .inr ⟨enabled .Pattern true (by simp),shape sub rfl⟩

private theorem identifier {args : List Argument}
    (d : Derivation cfg (productions cfg) ρ [.call .ForBinding args] ts rest)
    (disabled : bindArgs cfg ρ args .Pattern = false) :
    d.forest.map (fun n => n.children.map slot) = [[.call .BindingIdentifier]] := by
  cases d with
  | call rule enabled sub _ more =>
    cases more
    change _ ∈ rulesForBinding at rule
    simp only [rulesForBinding,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl
    · exact congrArg (fun xs => [xs]) (shape sub rfl)
    · have bad := enabled .Pattern true (by simp)
      rw [disabled] at bad
      contradiction

/-- The two using forms require an identifier. In particular, neither
can reach the defensive disposable-pattern branch of the runtime. -/
theorem declaration_shape (d : Parse cfg .ForDeclaration params ts) :
    (root d).children.map slot = [.call .LetOrConst,.call .ForBinding] ∨
      flags cfg params .Using = true ∧
      ((root d).children.map slot = [.word [117,115,105,110,103],.call .ForBinding] ∨
        flags cfg params .Await = true ∧ (root d).children.map slot =
          [.word [97,119,97,105,116],.word [117,115,105,110,103],.call .ForBinding]) ∧
      ((root d).children.getLast?.map fun n => n.children.map slot) =
        some [.call .BindingIdentifier] := by
  cases d with
  | call rule enabled sub _ more =>
    cases more
    change _ ∈ rulesForDeclaration at rule
    simp only [rulesForDeclaration,List.mem_cons,List.not_mem_nil,or_false] at rule
    rcases rule with rfl|rfl|rfl
    · exact .inl (shape sub rfl)
    · refine .inr ⟨enabled .Using true (by simp),.inl (shape sub rfl),?_⟩
      change (sub.forest.getLast?.map fun n => n.children.map slot) = some [.call .BindingIdentifier]
      generalize _ ++ [] = stream at sub
      cases sub with
      | word _ next =>
        cases next with
        | noLT _ last =>
          have one := identifier last rfl
          cases last with
          | call _ _ _ _ done =>
            cases done
            exact congrArg some (List.cons.inj one).1
    · refine .inr ⟨enabled .Using true (by simp),.inr ⟨enabled .Await true (by simp),
        shape sub rfl⟩,?_⟩
      change (sub.forest.getLast?.map fun n => n.children.map slot) = some [.call .BindingIdentifier]
      generalize _ ++ [] = stream at sub
      cases sub with
      | word _ n1 =>
        cases n1 with
        | noLT _ n2 =>
          cases n2 with
          | word _ n3 =>
            cases n3 with
            | noLT _ last =>
              have one := identifier last rfl
              cases last with
              | call _ _ _ _ done =>
                cases done
                exact congrArg some (List.cons.inj one).1

end Ecma262.Runtime.ForOfAudit
