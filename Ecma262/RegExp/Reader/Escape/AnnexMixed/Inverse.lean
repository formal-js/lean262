module

public import Ecma262.RegExp.Reader.Escape.AnnexMixed.Sequence

@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.AnnexMixed.Inverse
open Grammar PatternGrammar
open Mixed (Simple sequence sequence_snoc operand)
open Mixed.Inverse (Safe pts spelling_pts pts_input safe_append one two terminal)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def Fact (nt : NT) (ts : Grammar.Stream) (ρ : Env) (cs : List Node) : Prop :=
  let n := Node.production nt ts ρ cs
  match nt with
  | .SourceCharacter => ∃ p, ts = input [p] ∧ cs = [.terminal ts]
  | .PatternCharacter => ∃ p e, ts = input [p] ∧ cs = [.production .SourceCharacter ts e [.terminal ts]] ∧
      [p.val] ∉ SyntaxCharacter
  | .ExtendedPatternCharacter => ∃ p e, ts = input [p] ∧ cs = [.production .SourceCharacter ts e [.terminal ts]] ∧
      [p.val] ∉ excluded
  | .Atom | .ExtendedAtom | .Assertion => ∃ p, ts = input [p] ∧
      ∀ e, Represents (.production .Term ts e [n]) (operand p)
  | .Term => ∃ p, ts = input [p] ∧ Represents n (operand p)
  | .Alternative | .Disjunction | .Pattern => Represents n (sequence (pts ts))
  | .QuantifierPrefix | .Quantifier | .CharacterClass | .QuantifiableAssertion | .InvalidBracedQuantifier => False
  | _ => True

def Raw : Node → Prop
  | .production nt ts ρ cs => Fact nt ts ρ cs
  | _ => True

def allowed : Atom → Bool
  | .chars xs => xs.all (fun x => ![92,42,43,63,40,41,91,93,123,125,124].contains x)
  | .call nt _ => match nt with
    | .CharacterClass | .QuantifierPrefix | .Quantifier | .QuantifiableAssertion | .InvalidBracedQuantifier => false
    | _ => true
  | _ => true

variable {c : Config} {ρ : Env} {ts rest : Grammar.Stream} {rhs : List Atom}
  {nt : NT} {args : List Argument}

theorem call_allowed {children} (h : Raw (.production nt ts ρ children)) :
    allowed (.call nt args) = true := by
  rw [allowed]
  all_goals rintro rfl; exact h

theorem permitted (d : Chart.D c ρ rhs ts rest)
    (safe : Safe (d.forest.flatMap Node.span)) (ih : ∀ n ∈ d.forest, Raw n) :
    rhs.all allowed = true := by
  induction d with
  | done => rfl
  | noLT _ _ rec | look _ _ rec => exact rec safe ih
  | skip _ rec => exact rec safe ih
  | take _ rec => exact (Bool.and_eq_true_iff.mp (rec safe ih)).2
  | chars eq _ rec =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,safe_append] at safe ih
    refine Bool.and_eq_true_iff.mpr ⟨?_,rec safe.2 (fun n mem => ih n (.tail _ mem))⟩
    have h := safe.1
    rw [Safe,spelling_pts,pts_input,eq] at h
    simp only [allowed,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
    exact fun p mem bad => h p mem (List.contains_iff_mem.mp bad)
  | char _ _ rec | word _ _ rec | token _ _ _ rec =>
    simp only [Derivation.forest,List.flatMap_cons,safe_append] at safe ih
    exact rec safe.2 (fun n mem => ih n (.tail _ mem))
  | call _ _ _ _ _ _ rec =>
    simp only [Derivation.forest,List.flatMap_cons,safe_append] at safe ih
    exact Bool.and_eq_true_iff.mpr
      ⟨call_allowed (ih _ (.head _)),rec safe.2 (fun n mem => ih n (.tail _ mem))⟩

variable {r : Rule}

theorem inferred (main : (c.annexB && !c.unicodePattern) = true)
    (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs ts rest)
    (check : r.check.holds c (spelling (d.forest.flatMap Node.span)) = true)
    (safe : Safe (d.forest.flatMap Node.span)) (ih : ∀ n ∈ d.forest, Raw n) :
    Fact nt (d.forest.flatMap Node.span) ρ d.forest := by
  have possible : r ∈ (productions c nt).filter (fun r : Rule => r.rhs.all allowed) := List.mem_filter.mpr
    ⟨mem,permitted d safe ih⟩
  clear mem
  unfold Fact
  dsimp only
  split
  · change r ∈ [⟨[],[.char .any],.always⟩] at possible
    obtain rfl := List.mem_singleton.mp possible
    obtain ⟨p,eq⟩ := Mixed.Inverse.source d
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
  · rw [productions,ite_eq_left main] at possible
    change r ∈ [⟨[],[.call .SourceCharacter []],.exclude excluded⟩] at possible
    obtain rfl := List.mem_singleton.mp possible
    obtain ⟨x,e,children,eq⟩ := one d
    rw [eq] at ih check ⊢
    obtain ⟨p,rfl,rfl⟩ := ih _ (.head _)
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] at check ⊢
    refine ⟨p,e,rfl,rfl,?_⟩
    change (!excluded.contains [p.val]) = true at check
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
      exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
    · obtain rfl := List.mem_singleton.mp tail
      rw [terminal 46 d]
      exact ⟨46,rfl,fun _ => ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
  · rw [productions,ite_eq_left main] at possible
    change r ∈ [⟨[],[.chars [46]],.always⟩,⟨[],[.call .ExtendedPatternCharacter []],.always⟩] at possible
    rcases List.mem_cons.mp possible with rfl|tail
    · rw [terminal 46 d]
      exact ⟨46,rfl,fun _ => ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
    · obtain rfl := List.mem_singleton.mp tail
      obtain ⟨x,e,children,eq⟩ := one d
      rw [eq] at ih ⊢
      obtain ⟨p,f,rfl,rfl,plain⟩ := ih _ (.head _)
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      have lit : operand p = .literal (some p.val) := by
        simp [excluded] at plain
        simp [operand,plain]
      refine ⟨p,rfl,fun _ => ?_⟩
      rw [lit]
      exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
  · have eq : productions c .Assertion = rulesAssertion_B := by
      change (if c.annexB && !c.unicodePattern then rulesAssertion_B else _) = _
      rw [main];rfl
    rw [eq] at possible
    change r ∈ [⟨[],[.chars [94]],.always⟩,⟨[],[.chars [36]],.always⟩] at possible
    rcases List.mem_cons.mp possible with rfl|tail
    · rw [terminal 94 d]
      exact ⟨94,rfl,fun _ => ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
    · obtain rfl := List.mem_singleton.mp tail
      rw [terminal 36 d]
      exact ⟨36,rfl,fun _ => ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
  · have eq : productions c .Term = rulesTerm_B := by
      change (if c.annexB && !c.unicodePattern then rulesTerm_B else _) = _
      rw [main];rfl
    rw [eq] at possible
    change r ∈ [
      ⟨[(.UnicodeMode,true)],[.call .Assertion [.on .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩,
      ⟨[(.UnicodeMode,true)],[.call .Atom [.on .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩,
      ⟨[(.UnicodeMode,false)],[.call .Assertion assertArgs],.always⟩,
      ⟨[(.UnicodeMode,false)],[.call .ExtendedAtom named],.always⟩] at possible
    simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
    rcases possible with rfl|rfl|rfl|rfl
    all_goals
      obtain ⟨x,e,children,tree⟩ := one d
      rw [tree] at ih ⊢
      obtain ⟨p,rfl,rep⟩ := ih _ (.head _)
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      exact ⟨p,rfl,rep ρ⟩
  · change r ∈ rulesAlternative at possible
    simp only [rulesAlternative,List.mem_cons,List.not_mem_nil,or_false] at possible
    rcases possible with rfl|rfl
    · rw [Mixed.Inverse.empty d]; exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩
    · obtain ⟨x,e,left,y,f,right,tree⟩ := two d
      rw [tree] at ih ⊢
      have a : Represents (.production .Alternative x e left) (sequence (pts x)) := ih _ (.head _)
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
  · rw [productions,ite_eq_left main] at possible
    exact List.not_mem_nil possible
  · rw [productions,ite_eq_left main] at possible
    exact List.not_mem_nil possible
  · trivial


theorem every_child (main : (c.annexB && !c.unicodePattern) = true)
    (d : Chart.D c ρ rhs ts rest) (safe : Safe (d.forest.flatMap Node.span)) :
    ∀ n ∈ d.forest, Raw n := by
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
theorem result {ps : Source} (main : (c.annexB && !c.unicodePattern) = true)
    (d : Parse c .Pattern args (input ps)) (ok : ∀ p ∈ ps, Simple p.val) :
    Represents (root d) (sequence ps) := by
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
  have proof := every_child main d safe (root d) (by rw [head.1];exact .head _)
  obtain ⟨e,cs,h⟩ := head.2
  rw [h] at proof ⊢
  change Represents _ (sequence (pts (input ps))) at proof
  rw [pts_input] at proof
  exact proof


theorem accepted_meaning {ps : Source} {node : Node} {named : Bool}
    (h : ∀ p ∈ ps, Simple p.val) (ok : accepted true false false named ps node) :
    Represents node (sequence ps) := by
  obtain ⟨_,d,_,rfl,_⟩ := ok
  exact result rfl d h

/-- The first-pass result is forced for every successful parse in the
fragment. This does not infer lack of GroupName from an input substring. -/
theorem first_pass {ps : Source} {node : Node}
    (h : ∀ p ∈ ps, Simple p.val) (ok : success true ps false false node) :
    accepted true false false false ps node ∧ Represents node (sequence ps) := by
  obtain ⟨first,pass,chosen⟩ := ok
  have rep := accepted_meaning h pass
  rw [rep.unnamed,ite_eq_right (by decide)] at chosen
  subst node
  exact ⟨pass,rep⟩

end Ecma262.RegExp.Reader.Respell.AnnexMixed.Inverse
