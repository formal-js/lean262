module

public import Ecma262.Runtime.LoopAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open Grammar ScriptSyntax

/-- The induction hypothesis needed of each direct child translation.
The distinction between a header body and a statement body comes from
the parsed nonterminal, even though both carry ScriptBody values. -/
inductive Typed : List Slot → List Piece → Prop
  | nil : Typed [] []
  | word (rest : Typed slots ps) : Typed (.word text :: slots) (.word text :: ps)
  | expr (rest : Typed slots ps) : Typed (.call .Expression :: slots) (.expr e :: ps)
  | variables (rest : Typed slots ps) :
      Typed (.call .VariableDeclarationList :: slots) (.bindings xs :: ps)
  | lexical (rest : Typed slots ps) : Typed (.call .LexicalDeclaration :: slots) (.body d :: ps)
  | body (rest : Typed slots ps) : Typed (.call .Statement :: slots) (.body s :: ps)

variable {r : Realm} {cfg source : Config} {opts : Options} {path : List Nat} {tail : Bool}
    {ns : List Node} {ts : Stream} {ρ : Env} {nt : NT} {ps : List Piece}
    {head : Header} {check inc : Bool} {params : List Argument}

theorem Typed.optional {flag : Bool} {slots : List Slot}
    (all : Typed (optionalExpr flag ++ slots) ps) :
    ∃ (e : Option Syntax.Expr) (rest : List Piece), e.isSome = flag ∧ ps = e.toList.map Piece.expr ++ rest ∧
      Typed slots rest := by
  cases flag with
  | false => exact ⟨none,_,rfl,rfl,all⟩
  | true =>
    change Typed (.call .Expression :: slots) ps at all
    cases all with
    | expr more => exact ⟨some _,_,rfl,rfl,more⟩

theorem Typed.header {slots : List Slot} (all : Typed (head.slots ++ slots) ps) :
    ∃ (init : Initial) (rest : List Piece), init.header = head ∧ ps = init.parts ++ rest ∧ Typed slots rest := by
  cases head with
  | expression flag =>
    rw [Header.slots,List.append_assoc] at all
    obtain ⟨e,_,present,rfl,more⟩ := all.optional
    cases more with
    | word tail => exact ⟨.expression e,_,by rw [Initial.header,present],by simp [Initial.parts],tail⟩
  | variables =>
    cases all with
    | word keyword =>
      cases keyword with
      | variables decl =>
        cases decl with
        | word more => exact ⟨.variables _,_,rfl,rfl,more⟩
  | lexical =>
    cases all with
    | lexical more => exact ⟨.lexical _,_,rfl,rfl,more⟩

theorem Typed.classic (all : Typed (forSlots head check inc) ps) :
    ∃ (init : Initial) (test update : Option Syntax.Expr) (s : ScriptBody),
      init.header = head ∧ test.isSome = check ∧ update.isSome = inc ∧
      ps = forParts init test update s := by
  cases all with
  | word keyword =>
    cases keyword with
    | word rest =>
      obtain ⟨init,_,h,rfl,more⟩ := Typed.header rest
      simp only [tailSlots,List.append_assoc] at more
      obtain ⟨test,_,t,rfl,next⟩ := more.optional
      cases next with
      | word after =>
        obtain ⟨update,_,i,rfl,last⟩ := after.optional
        cases last with
        | word body =>
          cases body with
          | body finish =>
            cases finish
            rename_i stmt
            exact ⟨init,test,update,stmt,h,t,i,by simp [forParts]⟩

theorem parsed_while (d : Parse source .WhileStatement params ts)
    (valid : accepted r opts cfg (root d) = .ok ())
    (parts : pieces r opts .WhileStatement (root d).children path cfg tail = .ok ps)
    (typing : Typed ((root d).children.map slot) ps) :
    ∃ (e : Syntax.Expr) (s : ScriptBody),
      ps = [.word [119,104,105,108,101],.word [40],.expr e,.word [41],.body s] ∧
      compile r opts (root d) path cfg tail =
        .ok (.body (loopBody (.while e.code s.code) s.variables)) := by
  rw [while_shape] at typing
  cases typing with
  | word kw =>
    cases kw with
    | word lp =>
      cases lp with
      | expr test =>
        cases test with
        | word rp =>
          cases rp with
          | body last =>
            cases last
            cases d with
            | call _ _ _ _ more =>
              cases more
              exact ⟨_,_,rfl,compile_while valid parts⟩

theorem parsed_do (d : Parse source .DoWhileStatement params ts)
    (valid : accepted r opts cfg (root d) = .ok ())
    (parts : pieces r opts .DoWhileStatement (root d).children path cfg tail = .ok ps)
    (typing : Typed ((root d).children.map slot) ps) :
    ∃ (e : Syntax.Expr) (s : ScriptBody),
      ps = [.word [100,111],.body s,.word [119,104,105,108,101],.word [40],.expr e,
        .word [41],.word [59]] ∧
      compile r opts (root d) path cfg tail =
        .ok (.body (loopBody (.doWhile s.code e.code) s.variables)) := by
  rw [do_shape] at typing
  cases typing with
  | word kw =>
    cases kw with
    | body stmt =>
      cases stmt with
      | word w =>
        cases w with
        | word lp =>
          cases lp with
          | expr test =>
            cases test with
            | word rp =>
              cases rp with
              | word last =>
                cases last
                cases d with
                | call _ _ _ _ more =>
                  cases more
                  exact ⟨_,_,rfl,compile_do valid parts⟩

theorem parsed_for (d : Parse source .ForStatement params ts)
    (valid : accepted r opts cfg (root d) = .ok ())
    (parts : pieces r opts .ForStatement (root d).children path cfg tail = .ok ps)
    (typing : Typed ((root d).children.map slot) ps) :
    ∃ init test update s, ps = forParts init test update s ∧
      compile r opts (root d) path cfg tail =
        if init.conflict s then .error .syntaxError
        else .ok (.body (classic cfg init test update s)) := by
  obtain ⟨head,check,inc,shape⟩ := for_shape d
  rw [shape] at typing
  obtain ⟨init,test,update,s,_,_,_,rfl⟩ := typing.classic
  cases d with
  | call _ _ _ _ more =>
    cases more
    exact ⟨_,_,_,_,rfl,compile_for valid parts⟩

end Ecma262.Runtime.LoopAudit
