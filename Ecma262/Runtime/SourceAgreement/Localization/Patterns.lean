module

public import Ecma262.Runtime.SourceAgreement.Localization.Rest

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar Layouts Nesting Comma Residual

theorem arrayAssignment (c : Config) (n m d : Nat) : Safe c n m d .ArrayAssignmentPattern :=
  delimited (list := .AssignmentElementList) (rest := .AssignmentRestElement)
    (l := [91]) (r := [93]) (holes := true)
    ⟨rfl,rfl,.AssignmentElisionElement,rfl,.inr ⟨.AssignmentElement,rfl,⟨rfl,by decide⟩,rfl⟩⟩
    (directRest rfl rfl rfl (by decide)) rfl

theorem arrayBinding (c : Config) (n m d : Nat) : Safe c n m d .ArrayBindingPattern :=
  delimited (list := .BindingElementList) (rest := .BindingRestElement)
    (l := [91]) (r := [93]) (holes := true)
    ⟨rfl,rfl,.BindingElisionElement,rfl,.inr ⟨.BindingElement,rfl,⟨rfl,by decide⟩,rfl⟩⟩
    (directRest rfl rfl rfl (by decide)) rfl

theorem objectAssignment (c : Config) (n m d : Nat) : Safe c n m d .ObjectAssignmentPattern :=
  delimited (list := .AssignmentPropertyList) (rest := .AssignmentRestProperty)
    (l := [123]) (r := [125]) (holes := false)
    ⟨rfl,rfl,.AssignmentProperty,rfl,.inl ⟨⟨rfl,by decide⟩,rfl⟩⟩
    (directRest rfl rfl rfl (by decide)) rfl

theorem objectBinding (c : Config) (n m d : Nat) : Safe c n m d .ObjectBindingPattern :=
  delimited (list := .BindingPropertyList) (rest := .BindingRestProperty)
    (l := [123]) (r := [125]) (holes := false)
    ⟨rfl,rfl,.BindingProperty,rfl,.inl ⟨⟨rfl,by decide⟩,rfl⟩⟩
    (directRest rfl rfl rfl (by decide)) rfl

private theorem functionRest (c : Config) : RestRule c .FunctionRestParameter := by
  refine ⟨?_,rfl,by decide⟩
  intro env ts rest xs p
  obtain ⟨slot,m,h⟩ := layout rfl p
  change slot ∈ [[.call .BindingRestElement Holes.args]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  cases h with
  | call syn child more =>
    cases more
    have ok := directRest (c := c) syn rfl rfl (by decide)
    simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] using ok.starts child

theorem formalParameters (c : Config) (n m d : Nat) : Safe c n m d .FormalParameters :=
  bare (list := .FormalParameterList) (holes := false)
    ⟨rfl,rfl,.FormalParameter,rfl,.inl ⟨⟨rfl,by decide⟩,rfl⟩⟩ (functionRest c) rfl

private def yielded := Atom.call .AssignmentExpression [.pass .In,.on .Yield,.pass .Await]
private def yieldRows : List (List Atom) := [[],[yielded],[.word [42],yielded]]
private def yieldToken := Atom.word [121,105,101,108,100]

private def pick : Stream → List Atom × List Nat
  | [] => ([],[])
  | t :: ts =>
    if t.text.map Fin.val = [42] then ([.word [42],yielded],[1,ts.length])
    else ([yielded],[ts.length+1])

private theorem yieldForm (h : Fits c env slots xs) (m : slots ∈ yieldRows) :
    (slots,xs.map width) = pick (xs.flatMap Node.span) := by
  simp only [yieldRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h;rfl
  · unfold yielded at h
    cases h with
    | @call _ _ part _ _ _ _ syn p more =>
      cases more
      cases part with
      | nil => exact ((Holes.nonempty syn p rfl).1 rfl).elim
      | cons t ts =>
        have ne : t.text.map Fin.val ≠ [42] := fun k => excluded p rfl (.inr k)
        simp [pick,width,Node.span,ne,yielded]
  · obtain ⟨_,_,rfl,e,k⟩ := Holes.stripWord h
    unfold yielded at k
    cases k with
    | call _ p more =>
      cases more
      simp [pick,width,Node.span,e,yielded]

theorem yieldExpression (c : Config) (n m d : Nat) : Safe c n m d .YieldExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,a,_,b,x,y,bad⟩ := bad
  have forms : rows c .YieldExpression = yieldRows.map (yieldToken :: ·) := rfl
  rw [forms] at a b
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp a
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp b
  obtain ⟨_,_,rfl,_,k⟩ := Holes.stripWord x
  obtain ⟨_,_,rfl,_,l⟩ := Holes.stripWord y
  have eq := (List.cons.inj (p.span.trans q.span.symm)).2
  obtain ⟨rfl,same⟩ := Prod.mk.inj
    ((yieldForm k u).trans ((congrArg pick eq).trans (yieldForm l v).symm))
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (congrArg (List.cons 1) same))

def selected : NT → Bool
  | .ArgumentList | .ElementList | .YieldExpression
  | .ArrayAssignmentPattern | .ArrayBindingPattern
  | .ObjectAssignmentPattern | .ObjectBindingPattern | .FormalParameters => true
  | _ => false

theorem sound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact argumentList _ _ _ _
  · exact elementList _ _ _ _
  · exact yieldExpression _ _ _ _
  · exact arrayAssignment _ _ _ _
  · exact arrayBinding _ _ _ _
  · exact objectAssignment _ _ _ _
  · exact objectBinding _ _ _ _
  · exact formalParameters _ _ _ _
  · contradiction

def filtered (c : Config) (n m d : Nat) :=
  (Holes.filtered c n m d).filter fun nt => !selected nt

open SourceCode SourceRejection

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (Spread.filtered (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Holes.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d =>
    (bad n m d).refine _ fun _ yes => sound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Spread
