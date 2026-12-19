module

public import Ecma262.Runtime.ParameterAudit.Metadata

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ParameterAudit
open Grammar ScriptSyntax
open DeclarationAudit (compile childrenAt children_cons children_nil terminal)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {ts : Stream} {ρ : Env} {xs : List Node} {nt : NT} {f : Frame}
    {ps : List Parameter} {answer : Syntax.Translation (List Piece)}

private theorem binding (allowed : nt = .BindingElement ∨ nt = .SingleNameBinding ∨
    nt = .BindingRestElement) (h : childrenAt r opts cfg path 0 xs = .ok parts) :
    compile r opts cfg path (.production nt ts ρ xs) =
      DestructuringAudit.compile r cfg nt parts := by
  apply DestructuringAudit.compile_at nt _ _ _
  · rcases allowed with rfl|rfl|rfl <;> decide
  · simpa [DestructuringAudit.children,childrenAt,Bool.and_false] using h
  · rcases allowed with rfl|rfl|rfl <;> rfl

theorem initializer_input {x : Syntax.Expr} {eq : Stream}
    (rhs : compile r opts cfg (1::path) node = .ok (.expr x)) :
    inputs r opts cfg path (.production .Initializer ts ρ [.terminal eq,node]) :=
  ⟨_,DeclarationAudit.compile_initializer rhs⟩

theorem named_element {id : Frame} {a : Stream} {σ : Env} {n : JSString}
    (identifier : compile r opts cfg (0::0::path) (id.node .BindingIdentifier) = .ok (.name n)) :
    compile r opts cfg path (.production .BindingElement ts ρ
      [.production .SingleNameBinding a σ [id.node .BindingIdentifier]]) =
      .ok (.pattern (.element (.mk (.bindingName n) none))) := by
  rw [binding (.inl rfl) (children_cons (binding (ts := a) (ρ := σ) (.inr (.inl rfl))
    (children_cons identifier children_nil)) children_nil)]
  rfl

theorem element {e : Frame} (shape : Element e)
    (ok : inputs r opts cfg path (.production .FormalParameter ts ρ [e.node .BindingElement])) :
    ∃ ps, Compiled r opts cfg path .FormalParameter ⟨ts,ρ,[e.node .BindingElement]⟩ ps := by
  cases shape with
  | @named _ _ a σ id =>
    obtain ⟨⟨⟨⟨n,bound,ident⟩,_⟩,_⟩,_⟩ := ok
    refine ⟨[.mk n none false],⟨⟨bound,rfl,rfl,by exact ⟨by simp,rfl⟩⟩,?_⟩⟩
    erw [compile_node (nt := .FormalParameter) (by decide) (children_cons (named_element ident) children_nil)]
    rfl
  | @defaultName b τ a σ id init =>
    obtain ⟨⟨⟨⟨n,bound,ident⟩,⟨x,i⟩,_⟩,_⟩,_⟩ := ok
    refine ⟨[.mk n (some x.code) false],⟨⟨bound,rfl,rfl,by exact ⟨by simp,rfl⟩⟩,?_⟩⟩
    have single : compile r opts cfg (0::0::path) (.production .SingleNameBinding a σ
        [id.node .BindingIdentifier,init.node .Initializer]) =
        .ok (.pattern (.element (.mk (.bindingName n) (some x.code)))) := by
      rw [binding (.inr (.inl rfl)) (children_cons ident (children_cons i children_nil))]
      rfl
    have elem : compile r opts cfg (0::path) (.production .BindingElement b τ
        [.production .SingleNameBinding a σ [id.node .BindingIdentifier,init.node .Initializer]]) =
        .ok (.pattern (.element (.mk (.bindingName n) (some x.code)))) := by
      rw [binding (.inl rfl) (children_cons single children_nil)]
      rfl
    erw [compile_node (nt := .FormalParameter) (by decide) (children_cons elem children_nil)]
    rfl
  | @pattern a σ f =>
    obtain ⟨⟨⟨p,bound,pat⟩,_⟩,_⟩ := ok
    refine ⟨[.pattern p none false],⟨⟨?_,rfl,rfl,by exact ⟨by simp,rfl⟩⟩,?_⟩⟩
    · simp only [parameterNames,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact bound
    have elem : compile r opts cfg (0::path) (.production .BindingElement a σ [f.node .BindingPattern]) =
        .ok (.pattern (.element (.mk (.binding p) none))) := by
      rw [binding (.inl rfl) (children_cons pat children_nil)]
      rfl
    erw [compile_node (nt := .FormalParameter) (by decide) (children_cons elem children_nil)]
    rfl
  | @defaultPattern a σ f init =>
    obtain ⟨⟨⟨p,bound,pat⟩,⟨x,i⟩,_⟩,_⟩ := ok
    refine ⟨[.pattern p (some x.code) false],⟨⟨?_,rfl,rfl,by exact ⟨by simp,rfl⟩⟩,?_⟩⟩
    · simp only [parameterNames,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact bound
    have elem : compile r opts cfg (0::path) (.production .BindingElement a σ
        [f.node .BindingPattern,init.node .Initializer]) =
        .ok (.pattern (.element (.mk (.binding p) (some x.code)))) := by
      rw [binding (.inl rfl) (children_cons pat (children_cons i children_nil))]
      rfl
    erw [compile_node (nt := .FormalParameter) (by decide) (children_cons elem children_nil)]
    rfl

theorem rest_element {e : Frame} (shape : Rest e)
    (ok : inputs r opts cfg path (.production .FunctionRestParameter ts ρ [e.node .BindingRestElement])) :
    ∃ ps, Compiled r opts cfg path .FunctionRestParameter ⟨ts,ρ,[e.node .BindingRestElement]⟩ ps := by
  cases shape with
  | @named e a σ id dots =>
    obtain ⟨⟨_,⟨n,bound,ident⟩,_⟩,_⟩ := ok
    refine ⟨[.mk n none true],⟨⟨bound,rfl,rfl,rfl⟩,?_⟩⟩
    have elem : compile r opts cfg (0::path) (.production .BindingRestElement a σ
        [.terminal e,id.node .BindingIdentifier]) = .ok (.pattern (.rest (.bindingName n))) := by
      rw [binding (.inr (.inr rfl)) (children_cons terminal (children_cons ident children_nil)),dots]
      rfl
    erw [compile_node (nt := .FunctionRestParameter) (by decide) (children_cons elem children_nil)]
    rfl
  | @pattern e a σ f dots =>
    obtain ⟨⟨_,⟨p,bound,pat⟩,_⟩,_⟩ := ok
    refine ⟨[.pattern p none true],⟨⟨?_,rfl,rfl,rfl⟩,?_⟩⟩
    · simp only [parameterNames,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact bound
    have elem : compile r opts cfg (0::path) (.production .BindingRestElement a σ
        [.terminal e,f.node .BindingPattern]) = .ok (.pattern (.rest (.binding p))) := by
      rw [binding (.inr (.inr rfl)) (children_cons terminal (children_cons pat children_nil)),dots]
      rfl
    erw [compile_node (nt := .FunctionRestParameter) (by decide) (children_cons elem children_nil)]
    rfl

theorem arrow_id {id : Frame} (kind : nt = .ArrowParameters ∨ nt = .AsyncArrowBindingIdentifier)
    (ok : inputs r opts cfg path (.production nt ts ρ [id.node .BindingIdentifier])) :
    ∃ ps, Compiled r opts cfg path nt ⟨ts,ρ,[id.node .BindingIdentifier]⟩ ps := by
  rcases kind with rfl|rfl
  all_goals
    obtain ⟨⟨n,bound,ident⟩,_⟩ := ok
    refine ⟨[.mk n none false],⟨⟨bound,rfl,rfl,trivial⟩,?_⟩⟩
  · erw [compile_arrow (.inl rfl) (children_cons ident children_nil)]
    cases cfg.strict <;> rfl
  · erw [compile_node (nt := .AsyncArrowBindingIdentifier) (by decide) (children_cons ident children_nil)]
    rfl

end Ecma262.Runtime.ParameterAudit
