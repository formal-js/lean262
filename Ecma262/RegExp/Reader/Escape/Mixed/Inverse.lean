module

public import Ecma262.RegExp.Reader.Escape.Mixed.Raw

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Inverse
open Grammar PatternGrammar Context
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {k : Context} {c : Config} {ρ : Env} {ts rest : Grammar.Stream} {rhs : List Atom}
  {nt : NT} {args : List Argument} {r : Rule}

theorem inferred (main : (c.annexB && !c.unicodePattern) = false)
    (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs ts rest)
    (check : r.check.holds c (spelling (d.forest.flatMap Node.span)) = true)
    (safe : Safe (d.forest.flatMap Node.span)) (ih : ∀ n ∈ d.forest, Raw k n) :
    Fact k nt (d.forest.flatMap Node.span) ρ d.forest := by
  have possible : r ∈ (productions c nt).filter (fun r : Rule => r.rhs.all allowed) := List.mem_filter.mpr
    ⟨mem,permitted d safe ih⟩
  clear mem
  unfold Fact
  dsimp only
  split
  · change r ∈ [⟨[],[.char .any],.always⟩] at possible
    obtain rfl := List.mem_singleton.mp possible
    obtain ⟨p,eq⟩ := source d
    rw [eq]
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
    exact ⟨p,rfl,trivial⟩
  · change r ∈ [⟨[],[.call .SourceCharacter []],.exclude SyntaxCharacter⟩] at possible
    obtain rfl := List.mem_singleton.mp possible
    obtain ⟨x,e,children,eq⟩ := one d
    rw [eq] at ih check ⊢
    obtain ⟨p,rfl,rfl⟩ := ih _ (.head _)
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] at check ⊢
    refine ⟨p,e,rfl,rfl,?_⟩
    change (!SyntaxCharacter.contains [p.val]) = true at check
    simpa using check
  · change r ∈ [⟨[],[.call .PatternCharacter []],.always⟩,⟨[],[.chars [46]],.always⟩] at possible
    rcases List.mem_cons.mp possible with rfl|tail
    · obtain ⟨x,e,children,eq⟩ := one d
      rw [eq] at ih ⊢
      obtain ⟨p,f,rfl,rfl,plain⟩ := ih _ (.head _)
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      have lit : operand p = .literal (some p.val) := by
        simp [SyntaxCharacter] at plain
        simp [operand,plain]
      refine ⟨p,rfl,fun _ => ?_⟩
      rw [lit]
      exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
    · obtain rfl := List.mem_singleton.mp tail
      rw [terminal 46 d]
      exact ⟨46,rfl,fun _ => ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩⟩
  · have eq : productions c .Assertion = rulesAssertion := by
      change (if c.annexB && !c.unicodePattern then rulesAssertion_B else _) = _
      rw [main];rfl
    rw [eq] at possible
    change r ∈ [⟨[],[.chars [94]],.always⟩,⟨[],[.chars [36]],.always⟩] at possible
    rcases List.mem_cons.mp possible with rfl|tail
    · rw [terminal 94 d]
      exact ⟨94,rfl,fun _ => ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩⟩
    · obtain rfl := List.mem_singleton.mp tail
      rw [terminal 36 d]
      exact ⟨36,rfl,fun _ => ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩⟩
  · have eq : productions c .Term = rulesTerm := by
      change (if c.annexB && !c.unicodePattern then rulesTerm_B else _) = _
      rw [main];rfl
    rw [eq] at possible
    change r ∈ [⟨[],[.call .Assertion pass],.always⟩,⟨[],[.call .Atom pass],.always⟩] at possible
    simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
    rcases possible with rfl|rfl
    all_goals
      obtain ⟨x,e,children,tree⟩ := one d
      rw [tree] at ih ⊢
      obtain ⟨p,rfl,rep⟩ := ih _ (.head _)
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      exact ⟨p,rfl,rep ρ⟩
  · change r ∈ rulesAlternative at possible
    simp only [rulesAlternative,List.mem_cons,List.not_mem_nil,or_false] at possible
    rcases possible with rfl|rfl
    · rw [empty d]; exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
    · obtain ⟨x,e,left,y,f,right,tree⟩ := two d
      rw [tree] at ih ⊢
      have a : Represents k (.production .Alternative x e left) (sequence (pts x)) := ih _ (.head _)
      obtain ⟨p,rfl,b⟩ := ih _ (.tail _ (.head _))
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      rw [show pts (x ++ input [p]) = pts x ++ [p] by
        simp [pts,List.flatMap_append,Chart.Verify.flat_input],sequence_snoc]
      exact a.next b _ _
  · change r ∈ [⟨[],[.call .Alternative pass],.always⟩] at possible
    obtain rfl := List.mem_singleton.mp possible
    obtain ⟨x,e,children,eq⟩ := one d
    rw [eq] at ih ⊢
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
    exact Represents.single (ih _ (.head _)) _ _ _ (.inr rfl)
  · change r ∈ rulesPattern at possible
    obtain rfl := List.mem_singleton.mp possible
    obtain ⟨x,e,children,eq⟩ := one d
    rw [eq] at ih ⊢
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
    exact Represents.single (ih _ (.head _)) _ _ _ (.inl rfl)
  · exact List.not_mem_nil possible
  · exact List.not_mem_nil possible
  · exact List.not_mem_nil possible
  · trivial


theorem every_child (k : Context) (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ rhs ts rest) (safe : Safe (d.forest.flatMap Node.span)) :
    ∀ n ∈ d.forest, Raw k n := by
  induction d with
  | done => simp [Derivation.forest]
  | noLT _ _ ih | look _ _ ih | skip _ ih | take _ ih => exact ih safe
  | word _ _ ih | char _ _ ih | chars _ _ ih | token _ _ _ ih =>
    simp only [Derivation.forest,List.flatMap_cons,safe_append] at safe ⊢
    intro n mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact True.intro
    · exact ih safe.2 n h
  | call mem _ sub check _ first second =>
    simp only [Derivation.forest,List.flatMap_cons,safe_append,Node.span] at safe ⊢
    intro n h
    rcases List.mem_cons.mp h with rfl|h
    · have e := List.append_cancel_right sub.forest_span
      rw [←e] at safe check
      have proof := inferred main mem sub check safe.1 (first safe.1)
      rw [e] at proof
      exact proof
    · exact second safe.2 n h

/-- Invert any parse, without assumptions about the parser's tie-breaking
or the capture count supplied to its grammar. The semantic result for this
fragment is determined by its input code points. -/
theorem result {ps : Source} (k : Context) (main : (c.annexB && !c.unicodePattern) = false)
    (d : Parse c .Pattern args (input ps)) (ok : ∀ p ∈ ps, Simple p.val) :
    Represents k (root d) (sequence ps) := by
  have head : d.forest = [root d] ∧ ∃ e cs, root d = .production .Pattern (input ps) e cs := by
    have h {ts : Grammar.Stream} (p : Parse c .Pattern args ts) :
        p.forest = [root p] ∧ ∃ e cs, root p = .production .Pattern ts e cs := by
      cases p with
      | call _ _ _ _ next => cases next; exact ⟨by simp [Derivation.forest,root],_,_,rfl⟩
    exact h d
  have safe : Safe (d.forest.flatMap Node.span) := by
    have e := d.forest_span
    rw [List.append_nil] at e
    rw [e,Safe,spelling_pts,pts_input]
    intro p h
    obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h
    exact ok p mem
  have proof := every_child k main d safe (root d) (by rw [head.1];exact .head _)
  obtain ⟨e,cs,h⟩ := head.2
  rw [h] at proof ⊢
  change Represents k _ (sequence (pts (input ps))) at proof
  rw [pts_input] at proof
  exact proof

end Ecma262.RegExp.Reader.Respell.Mixed.Inverse
