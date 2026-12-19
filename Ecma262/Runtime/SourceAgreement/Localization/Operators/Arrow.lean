module

public import Ecma262.Runtime.SourceAgreement.Localization.Operators.Assignment

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
open Grammar Layouts Chains Categories Nesting

private theorem tokenFree (w : Bool) (balance : (stamp t).1 = 0)
    (valid : action w .need (identify (spellingOf t)) = (.complete,5) ∨
      action w .need (identify (spellingOf t)) = (.need,5)) :
    Free w [t] := by
  refine ⟨by change 0 + (stamp t).1 = 0;rw [balance];rfl,?_,?_⟩
  · change (advance w initial t).mode ≠ .property
    rcases valid with e|e <;> simp [advance,initial,e]
  · change (advance w initial t).last 1 = none
    rcases valid with e|e <;> simp [advance,initial,e]

private theorem binding (p : Licensed c .BindingIdentifier env ts rest xs) (w : Bool) :
    ∃ t, ts = [t] ∧ Free w [t] := by
  have zero : depth ts = 0 := (summary p rfl).balance
  have atToken (t : Token) (eq : ts = [t])
      (valid : action w .need (identify (spellingOf t)) = (.complete,5) ∨
        action w .need (identify (spellingOf t)) = (.need,5)) :
      ∃ t, ts = [t] ∧ Free w [t] := by
    rw [eq,cons] at zero
    change (stamp t).1 + 0 = 0 at zero
    rw [Int.add_zero] at zero
    exact ⟨t,eq,tokenFree w zero valid⟩
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .Identifier []],[.word generatorWord],[.word Prefixes.waiting]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | call _ lic more =>
      cases more
      obtain ⟨t,rfl,k⟩ := Categories.identifier lic
      apply atToken t (by rw [←p.span];rfl)
      change kind (spellingOf t) = .ordinary at k
      unfold identify
      split
      · rename_i bad
        rcases bad with e|e|e <;> rw [e] at k <;> contradiction
      · rw [k];exact .inl rfl
  · obtain ⟨t,_,rfl,k,next⟩ := Holes.stripWord h
    cases next
    apply atToken t p.span.symm
    unfold spellingOf
    rw [k];cases w <;> decide
  · obtain ⟨t,_,rfl,k,next⟩ := Holes.stripWord h
    cases next
    apply atToken t p.span.symm
    unfold spellingOf
    rw [k];cases w <;> decide

private theorem arrowHead (p : Licensed c .ArrowParameters childEnv ts rest xs)
    (env : Env) (word : spellingOf t = arrowWord) (suffix : Stream) :
    Free (env .Await) ts ∧ whole ts = true ∧ ¬Yielding env (ts ++ t :: suffix) := by
  have shape := atomic (Enclosure.intact p rfl (n := 2) rfl)
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .BindingIdentifier Holes.args],
    [.call .CoverParenthesizedExpressionAndArrowParameterList Holes.args]] at m
  rw [←p.span] at shape ⊢
  rcases List.mem_cons.mp m with rfl|m
  · cases h with
    | call _ lic more =>
      cases more
      obtain ⟨_,rfl,info⟩ := binding lic (env .Await)
      refine ⟨info,shape,?_⟩
      rintro ⟨_,_,_,e,_,no⟩
      cases e
      exact no _ _ rfl word
  · cases List.mem_singleton.mp m
    cases h with
    | @call _ _ part _ _ _ _ _ lic more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at shape ⊢
      have info := free lic (w := env .Await) (by decide) ⟨by intros;contradiction,
        by intro bad;contradiction⟩ rfl rfl (by decide)
      have start : Normal env part := by
        intro _ v tail eq
        obtain ⟨_,inside,slots⟩ := layout rfl lic
        have begins : (rows c .CoverParenthesizedExpressionAndArrowParameterList).all
            (fun row => row.head? == some (.word [40])) := rfl
        obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp begins _ inside))
        obtain ⟨u,_,rfl,e,_⟩ := Holes.stripWord slots
        rw [←lic.span] at eq
        cases eq
        unfold spellingOf
        rw [e];decide
      have ne : part ≠ [] := by
        rintro rfl
        have bad := nullable lic
        contradiction
      exact ⟨info,shape,(start.append ne _).ordinary⟩


private theorem arrowEvent (info : Free (env .Await) ts) (word : spellingOf t = arrowWord)
    (ordinary : ¬Yielding env (ts ++ t :: suffix)) :
    Result env (ts ++ t :: suffix)
      ([if whole ts then arrow else asyncArrow],[(ts ++ t :: suffix).length]) := by
  have ok := Result.other ordinary (event info word rfl suffix)
  simpa only [decode,word,show arrowWord ≠ [63] by decide,ite_false,ite_true] using ok

theorem arrowResult (p : Licensed c .ArrowFunction childEnv ts rest xs) (env : Env) :
    Result env ts ([arrow],[ts.length]) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .ArrowParameters Holes.args,.word arrowWord,.call .ConciseBody [.pass .In]]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  cases h with
  | call _ lic next =>
    obtain ⟨t,ys,rfl,k,_⟩ := Holes.stripWord next
    obtain ⟨free,single,normal⟩ := arrowHead lic env (t := t) k (ys.flatMap Node.span)
    have ok := arrowEvent free k normal
    rw [single] at ok
    exact ok

private theorem explicitHead (p : Licensed c .AsyncArrowBindingIdentifier childEnv ts rest xs)
    (env : Env) (first : spellingOf t = asyncWord) :
    Free (env .Await) (t :: ts) ∧ whole (t :: ts) = false ∧ Normal env (t :: ts) := by
  have init0 : (advance (env .Await) initial t).level = 0 := by
    unfold spellingOf at first
    simp [advance,initial,stamp,first];rfl
  have mode : (advance (env .Await) initial t).mode = .complete := by
    simp [advance,initial,first];rfl
  have fresh : (advance (env .Await) initial t).last 1 = none := by
    simp [advance,initial,first];change (5:Nat) ≠ 0;decide
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .BindingIdentifier [.pass .Yield,.on .Await]]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  cases h with
  | @call _ _ name _ _ _ _ syn lic more =>
    cases more
    simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
    have scanName := contract (w := env .Await) lic (by decide)
      ⟨by intros;contradiction,by intro impossible;contradiction⟩
      (advance (env .Await) initial t) init0 (by rw [mode];rfl)
    have ne : name ≠ [] := by
      rintro rfl
      have bad := nullable lic
      contradiction
    refine ⟨⟨?_,?_,?_⟩,compound (xs := [t]) (List.cons_ne_nil _ _) ?_ ne,?_⟩
    · rw [next,level,init0,(summary lic syn).balance];rfl
    · rw [next,scanName.finalMode];decide
    · rw [last,next,scanName.stable 1 (by decide)];exact fresh
    · unfold spellingOf at first
      rw [cons,stamp,first];rfl
    · intro _ u us eq
      cases eq
      rw [first];decide

private theorem coverHead
    (p : Licensed c .CoverCallExpressionAndAsyncArrowHead (bindArgs c (bindArgs c env args) Holes.args)
      ts rest xs) :
    Free (env .Await) ts ∧ whole ts = false ∧ Normal env ts := by
  have ready := free p (w := env .Await) (by decide) ⟨by intros;contradiction,by intro;rfl⟩
    rfl rfl (by decide)
  have start := normal p (by decide)
  refine ⟨ready,?_,start⟩
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[memberCall,argumentCall]] at m
  cases List.mem_singleton.mp m
  rw [←p.span]
  cases h with
  | @call _ _ left _ _ _ _ syn lic more =>
    cases more with
    | call _ callArgs end' =>
      cases end'
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      refine compound ?_ (summary lic syn).balance (Payload.arguments callArgs).present
      rintro rfl
      have bad := nullable lic
      contradiction


theorem asyncResult (p : Licensed c .AsyncArrowFunction (bindArgs c env args) ts rest xs) :
    Result env ts ([asyncArrow],[ts.length]) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  let body := Atom.call .AsyncConciseBody [.pass .In]
  change _ ∈ [[Atom.word asyncWord,.call .AsyncArrowBindingIdentifier [.pass .Yield],.word arrowWord,body],
    [.call .CoverCallExpressionAndAsyncArrowHead Holes.args,.word arrowWord,body]] at m
  rw [←p.span]
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨t,_,rfl,k,tail⟩ := Holes.stripWord h
    cases tail with
    | call _ lic more =>
      obtain ⟨u,ys,rfl,word,_⟩ := Holes.stripWord more
      obtain ⟨free,divided,normal⟩ := explicitHead lic env (t := t) k
      have ok := arrowEvent (suffix := ys.flatMap Node.span) free (t := u) word
        (normal.append (List.cons_ne_nil _ _) _).ordinary
      rw [divided] at ok
      exact ok
  · cases List.mem_singleton.mp m
    cases h with
    | @call _ _ pre _ _ _ _ _ lic more =>
      obtain ⟨u,ys,rfl,word,_⟩ := Holes.stripWord more
      obtain ⟨free,divided,normal⟩ := coverHead lic
      have ne : pre ≠ [] := by
        rintro rfl
        have bad := nullable lic
        contradiction
      have ok := arrowEvent (suffix := ys.flatMap Node.span) free (t := u) word
        (normal.append ne _).ordinary
      rw [divided] at ok
      exact ok

end Ecma262.Runtime.SourceAgreement.Localization.Operators.Select
