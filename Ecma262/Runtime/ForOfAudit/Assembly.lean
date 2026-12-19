module

public import Ecma262.Runtime.ForOfAudit.Declaration

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ForOfAudit
open Grammar ScriptSyntax
open LoopAudit (Slot slot compile accepted pieces)

/-- The child translation hypotheses. No assumptions about success
of the loop's own checks or the assembled loop's behavior. -/
inductive Typed : List Slot → List Piece → Prop
  | nil : Typed [] []
  | word (rest : Typed ss ps) : Typed (.word text :: ss) (.word text :: ps)
  | ref (rest : Typed ss ps) : Typed (.call .LeftHandSideExpression :: ss) (.expr x :: ps)
  | assign (rest : Typed ss ps) :
      Typed (.call .LeftHandSideExpression :: ss) (.pattern (.assignment p) :: ps)
  | «variable» (rest : Typed ss ps) : Typed (.call .ForBinding :: ss) (.name n :: ps)
  | pattern (rest : Typed ss ps) : Typed (.call .ForBinding :: ss) (.pattern (.binding p) :: ps)
  | decl (rest : Typed ss ps) : Typed (.call .ForDeclaration :: ss) (.forDecl t :: ps)
  | expr (rest : Typed ss ps) : Typed (.call .Expression :: ss) (.expr rhs :: ps)
  | rhs (rest : Typed ss ps) : Typed (.call .AssignmentExpression :: ss) (.expr rhs :: ps)
  | stmt (rest : Typed ss ps) : Typed (.call .Statement :: ss) (.body s :: ps)
  | binding (rest : Typed ss ps) : Typed (.call .BindingIdentifier :: ss) (.name n :: ps)
  | init (rest : Typed ss ps) : Typed (.call .Initializer :: ss) (.expr init :: ps)

variable {r : Realm} {cfg src : Config} {opts : Options} {path : List Nat} {tail : Bool}
  {ts : Stream} {params : List Argument} {ss : List Slot} {ps : List Piece}
  {mode : Mode} {form : Origin}

private theorem Typed.opening (words : List (List Nat))
    (all : Typed (words.map Slot.word ++ ss) ps) :
    ∃ rest, ps = words.map Piece.word ++ rest ∧ Typed ss rest := by
  induction words generalizing ps with
  | nil => exact ⟨_,rfl,all⟩
  | cons w ws ih =>
    cases all with
    | word tail =>
      obtain ⟨_,rfl,t⟩ := ih tail
      exact ⟨_,rfl,t⟩

private theorem Typed.target (all : Typed (form.slots ++ ss) ps) :
    ∃ lhs rest, Lhs.origin lhs = form ∧ ps = lhs.parts ++ rest ∧ Typed ss rest := by
  cases form with
  | assignment =>
    cases all with
    | ref rest => exact ⟨.ref _,_,rfl,rfl,rest⟩
    | assign rest => exact ⟨.assign _,_,rfl,rfl,rest⟩
  | «variable» =>
    cases all with
    | word binding =>
      cases binding with
      | «variable» rest => exact ⟨.variable _,_,rfl,rfl,rest⟩
      | pattern rest => exact ⟨.pattern _,_,rfl,rfl,rest⟩
  | lexical =>
    cases all with
    | decl rest => exact ⟨.declaration _,_,rfl,rfl,rest⟩

private theorem Typed.last (all : Typed [.word mode.operator,.call mode.rhs,
    .word [41],.call .Statement] ps) :
    ∃ rhs s, ps = [.word mode.operator,.expr rhs,.word [41],.body s] := by
  cases all with
  | word expr =>
    cases mode <;> cases expr <;> rename_i close <;> cases close <;> rename_i stmt <;>
      cases stmt <;> rename_i last <;> cases last <;> exact ⟨_,_,rfl⟩

theorem Typed.standard (all : Typed (slots mode form) ps) :
    ∃ lhs rhs s, Lhs.origin lhs = form ∧ ps = parts mode lhs rhs s := by
  cases all with
  | word first =>
    rw [List.append_assoc] at first
    obtain ⟨_,rfl,body⟩ := opening mode.opening first
    obtain ⟨lhs,_,kind,rfl,rest⟩ := target body
    obtain ⟨rhs,s,rfl⟩ := last rest
    exact ⟨lhs,rhs,s,kind,by simp [parts]⟩

theorem Typed.annex (all : Typed initialized ps) :
    ∃ n init rhs s, ps = annexParts n init rhs s := by
  cases all
  iterate 9
    rename_i next
    cases next
  exact ⟨_,_,_,_,rfl⟩

/-- The inversion result is for an arbitrary parse from the generated
grammar. The child compiler only needs to respect the nonterminal
interfaces, including assignment-pattern refinement. -/
theorem parsed (d : Parse src .ForInOfStatement params ts)
    (good : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets)
      (root d) = true)
    (valid : accepted r opts cfg (root d) = .ok ())
    (children : pieces r opts .ForInOfStatement (root d).children path cfg tail = .ok ps)
    (typing : Typed ((root d).children.map slot) ps) :
    (∃ mode lhs rhs s, (root d).children.map slot = slots mode lhs.origin ∧
      (mode = .asyncValues → flags src params .Await = true) ∧ ps = parts mode lhs rhs s ∧
      compile r opts (root d) path cfg tail =
        if lhs.invalid s then .error .syntaxError else .ok (.body (assembled cfg mode lhs rhs s))) ∨
    (src.annexB = true ∧ src.strict = false ∧ ∃ n init rhs s, ps = annexParts n init rhs s ∧
      compile r opts (root d) path cfg tail =
        if cfg.strict || cfg.moduleGoal || !(cfg.annexB || r.browser) then .error .syntaxError
        else .ok (.body (initializedForIn n init rhs s))) := by
  rcases loop_shape d with ⟨m,f,shape,enabled⟩|⟨annex,sloppy,shape⟩
  · rw [shape] at typing
    obtain ⟨l,e,s,rfl,rfl⟩ := typing.standard
    refine .inl ⟨m,l,e,s,shape,enabled,rfl,?_⟩
    cases d with
    | call _ _ _ _ done => cases done; exact compile_standard good valid children
  · rw [shape] at typing
    obtain ⟨n,init,rhs,s,rfl⟩ := typing.annex
    refine .inr ⟨annex,sloppy,n,init,rhs,s,rfl,?_⟩
    cases d with
    | call _ _ _ _ done => cases done; exact compile_annex good valid children

end Ecma262.Runtime.ForOfAudit
