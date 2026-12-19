module

public import Ecma262.Runtime.DeclarationAudit.Static

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar

variable {c : Config} {ρ : Env} {ts rest : Stream}

/-- The no-LineTerminator requirement between the last keyword and
the first binding applies independently in both resource forms. -/
theorem using_form {rule : Rule} (member : rule ∈ productions c .UsingDeclaration)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    ∃ keyword bindings semi, d.forest = [keyword,bindings,.terminal [semi]] ∧
      Head .resource keyword ∧ bindings.symbol = some .BindingList ∧
      sameLine (bindings.span ++ semi :: rest) ∧ identifiersOnly bindings ∧
      semi.text.map Fin.val = [59] := by
  rw [(declaration_rules c).2.2.1] at member
  cases List.mem_singleton.mp member
  cases d with
  | word word next =>
    cases next with
    | noLT line next =>
      cases next with
      | call rule _ body _ next =>
        cases next with
        | word semi next =>
          cases next
          exact ⟨_,_,_,rfl,.resource (by simpa [spelling] using word),rfl,line,
            binding_list_identifiers rule body rfl,semi⟩

theorem await_using_form {rule : Rule} (member : rule ∈ productions c .AwaitUsingDeclaration)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    ∃ cover bindings semi, d.forest = [cover,bindings,.terminal [semi]] ∧
      cover.symbol = some .CoverAwaitExpressionAndAwaitUsingDeclarationHead ∧
      bindings.symbol = some .BindingList ∧ sameLine (bindings.span ++ semi :: rest) ∧
      identifiersOnly bindings ∧ semi.text.map Fin.val = [59] ∧
      ∀ (parse : Parse c .AwaitUsingDeclarationHead [] cover.span) bound,
        Refines c bindings bound →
        Head .asyncResource (root parse) ∧
        ∀ span, Refines c (.production .AwaitUsingDeclaration span ρ d.forest)
          (inner .asyncResource span ρ (root parse) bound [semi]) := by
  rw [(declaration_rules c).2.2.2.1] at member
  cases List.mem_singleton.mp member
  cases d with
  | call _ _ _ _ next =>
    cases next with
    | noLT line next =>
      cases next with
      | call rule _ body _ next =>
        cases next with
        | word semi next =>
          cases next
          refine ⟨_,_,_,rfl,rfl,rfl,line,binding_list_identifiers rule body rfl,semi,?_⟩
          intro parse bound refined
          exact ⟨refined_head parse,fun _ => .awaitUsing _ rfl parse refined⟩

private theorem let_or_const {rule : Rule} (member : rule ∈ productions c .LetOrConst)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    ∃ k, disposing k = false ∧ ∀ span, Head k (.production .LetOrConst span ρ d.forest) := by
  rw [(declaration_rules c).2.1] at member
  rcases List.mem_cons.mp member with eq|eq
  · cases eq
    cases d with
    | word word next =>
      cases next
      exact ⟨.mutable,rfl,fun _ => .letHead (by simpa [spelling] using word)⟩
  · cases List.mem_singleton.mp eq
    cases d with
    | word word next =>
      cases next
      exact ⟨.constant,rfl,fun _ => .constHead (by simpa [spelling] using word)⟩

/-- All three alternatives of the generated LexicalDeclaration grammar.
The +Await gate is on entering the third alternative. -/
theorem lexical_form {rule : Rule} (member : rule ∈ productions c .LexicalDeclaration)
    (enabled : ∀ p b, (p,b) ∈ rule.conditions → ρ p = b)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    (∃ k head bindings semi, d.forest = [head,bindings,.terminal [semi]] ∧
      Head k head ∧ disposing k = false ∧ bindings.symbol = some .BindingList ∧
      semi.text.map Fin.val = [59]) ∨
    (∃ decl, d.forest = [decl] ∧ decl.symbol = some .UsingDeclaration) ∨
    (ρ .Await = true ∧ ∃ decl, d.forest = [decl] ∧ decl.symbol = some .AwaitUsingDeclaration) := by
  rw [(declaration_rules c).1] at member
  rcases List.mem_cons.mp member with eq|tail
  · cases eq
    cases d with
    | call rule _ body _ next =>
      cases next with
      | call _ _ _ _ next =>
        cases next with
        | word semi next =>
          cases next
          obtain ⟨k,normal,head⟩ := let_or_const rule body
          exact .inl ⟨k,_,_,_,rfl,head _,normal,rfl,semi⟩
  rcases List.mem_cons.mp tail with eq|eq
  · cases eq
    cases d with
    | call _ _ _ _ next => cases next; exact .inr (.inl ⟨_,rfl,rfl⟩)
  · cases List.mem_singleton.mp eq
    cases d with
    | call _ _ _ _ next =>
      cases next
      exact .inr (.inr ⟨enabled .Await true (List.Mem.head _),_,rfl,rfl⟩)

theorem var_form {rule : Rule} (member : rule ∈ productions c .VariableStatement)
    (d : Derivation c (productions c) ρ rule.rhs ts rest) :
    ∃ keyword list semi, d.forest = [.terminal keyword,list,.terminal [semi]] ∧
      spelling keyword = varWord ∧ list.symbol = some .VariableDeclarationList ∧
      semi.text.map Fin.val = [59] := by
  rw [(declaration_rules c).2.2.2.2.2.2.2.2.1] at member
  cases List.mem_singleton.mp member
  cases d with
  | word word next =>
    cases next with
    | call _ _ _ _ next =>
      cases next with
      | word semi next =>
        cases next
        exact ⟨_,_,_,rfl,by simpa [spelling] using word,rfl,semi⟩

end Ecma262.Runtime.DeclarationAudit
