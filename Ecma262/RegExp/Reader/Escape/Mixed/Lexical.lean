module

public import Ecma262.RegExp.Reader.Escape.Mixed.Certified

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed.Printed
open Grammar Inverse
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

abbrev CleanText (ts : Grammar.Stream) := ∃ ps, ts = input ps ∧ ps.flatMap chunk = ps

def Meaning (nt : NT) (ts : Grammar.Stream) (cs : List Node) : Prop :=
  match nt with
  | .SourceCharacter => ∃ p, ts = input [p]
  | .RegularExpressionNonTerminator => ∃ p, ts = input [p] ∧ p.val ∉ [10,13,8232,8233]
  | .RegularExpressionBackslashSequence | .RegularExpressionClass => False
  | .RegularExpressionFirstChar | .RegularExpressionChar
  | .RegularExpressionChars | .RegularExpressionBody => CleanText ts
  | .RegularExpressionLiteral => ∃ left e right f flags xs ys ps,
      cs = [.terminal left,.production .RegularExpressionBody (input ps) e xs,
        .terminal right,.production .RegularExpressionFlags flags f ys] ∧ ps.flatMap chunk = ps
  | _ => True

def Holds : Node → Prop
  | .production nt ts _ cs => Meaning nt ts cs
  | _ => True

variable {c : Config} {ρ : Env} {ts rest : Grammar.Stream} {rhs : List Atom}
  {nt : NT} {r : Rule}

theorem initial {p : Nat} (d : Chart.D c ρ (.chars [p] :: rhs) ts rest)
    (safe : Safe (d.forest.flatMap Node.span)) : Simple p := by
  cases d with
  | chars eq _ =>
    simp only [Derivation.forest,List.flatMap_cons,Node.span,safe_append] at safe
    have h := safe.1
    rw [Safe,spelling_pts,pts_input,eq] at h
    exact h p (.head _)

theorem concat {x y : Grammar.Stream} (a : CleanText x) (b : CleanText y) : CleanText (x ++ y) := by
  obtain ⟨ps,rfl,u⟩ := a
  obtain ⟨qs,rfl,v⟩ := b
  exact ⟨ps ++ qs,List.map_append.symm,by rw [List.flatMap_append,u,v]⟩

theorem join {left right : NT}
    (a : ∀ x xs, Meaning left x xs → CleanText x) (b : ∀ y ys, Meaning right y ys → CleanText y)
    (d : Chart.D c ρ [.call left [],.call right []] ts rest)
    (ih : ∀ n ∈ d.forest, Holds n) : CleanText (d.forest.flatMap Node.span) := by
  obtain ⟨x,e,xs,y,f,ys,tree⟩ := two d
  rw [tree] at ih ⊢
  simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
  exact concat (a _ _ (ih _ (.head _))) (b _ _ (ih _ (.tail _ (.head _))))

theorem literal_shape (d : Chart.D c ρ
    [.chars [47],.call .RegularExpressionBody [],.chars [47],.call .RegularExpressionFlags []] ts rest)
    (ih : ∀ n ∈ d.forest, Holds n) :
    Meaning .RegularExpressionLiteral (d.forest.flatMap Node.span) d.forest := by
  cases d with
  | chars _ first =>
    cases first with
    | call _ _ _ _ next =>
      cases next with
      | chars _ after =>
        cases after with
        | call _ _ _ _ ending =>
          cases ending
          simp only [Derivation.forest] at ih ⊢
          have body := ih _ (.tail _ (.head _))
          obtain ⟨ps,eq,yes⟩ := body
          cases eq
          exact ⟨_,_,_,_,_,_,_,ps,rfl,yes⟩

theorem infer_body (mem : r ∈ productions c nt) (d : Chart.D c ρ r.rhs ts rest)
    (check : r.check.holds c (spelling (d.forest.flatMap Node.span)) = true)
    (safe : Safe (d.forest.flatMap Node.span)) (ih : ∀ n ∈ d.forest, Holds n) :
    Meaning nt (d.forest.flatMap Node.span) d.forest := by
  unfold Meaning
  split
  · change r ∈ rulesSourceCharacter at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨p,e⟩ := source d
    rw [e]
    exact ⟨p,rfl⟩
  · change r ∈ rulesRegularExpressionNonTerminator at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨x,e,cs,h⟩ := one d
    rw [h] at ih check ⊢
    obtain ⟨p,rfl⟩ := ih _ (.head _)
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] at check ⊢
    refine ⟨p,rfl,?_⟩
    change (!([[10],[13],[8232],[8233]] : List (List Nat)).contains [p.val]) = true at check
    simpa using check
  · change r ∈ rulesRegularExpressionBackslashSequence at mem
    obtain rfl := List.mem_singleton.mp mem
    exact initial d safe (.head _)
  · change r ∈ rulesRegularExpressionClass at mem
    obtain rfl := List.mem_singleton.mp mem
    exact (show ¬Simple 91 by simp [Simple]) (initial d safe)
  · change r ∈ rulesRegularExpressionFirstChar at mem
    simp only [rulesRegularExpressionFirstChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · obtain ⟨x,e,cs,h⟩ := one d
      rw [h] at ih check ⊢
      obtain ⟨p,rfl,line⟩ := ih _ (.head _)
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] at check ⊢
      change (!([[42],[92],[47],[91]] : List (List Nat)).contains [p.val]) = true at check
      simp at check
      refine ⟨[p],rfl,?_⟩
      rw [List.flatMap_cons,chunk_same p (by rw [List.mem_cons,not_or];exact ⟨check.2.2.1,line⟩)]
      rfl
    all_goals
      obtain ⟨_,_,_,e⟩ := one d
      rw [e] at ih
      exact False.elim (ih _ (.head _))
  · change r ∈ rulesRegularExpressionChar at mem
    simp only [rulesRegularExpressionChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · obtain ⟨x,e,cs,h⟩ := one d
      rw [h] at ih check ⊢
      obtain ⟨p,rfl,line⟩ := ih _ (.head _)
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] at check ⊢
      change (!([[92],[47],[91]] : List (List Nat)).contains [p.val]) = true at check
      simp at check
      refine ⟨[p],rfl,?_⟩
      rw [List.flatMap_cons,chunk_same p (by rw [List.mem_cons,not_or];exact ⟨check.2.1,line⟩)]
      rfl
    all_goals
      obtain ⟨_,_,_,e⟩ := one d
      rw [e] at ih
      exact False.elim (ih _ (.head _))
  · change r ∈ rulesRegularExpressionChars at mem
    simp only [rulesRegularExpressionChars,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · rw [Inverse.empty d];exact ⟨[],rfl,rfl⟩
    · exact join (fun _ _ => id) (fun _ _ => id) d ih
  · change r ∈ rulesRegularExpressionBody at mem
    obtain rfl := List.mem_singleton.mp mem
    exact join (fun _ _ => id) (fun _ _ => id) d ih
  · change r ∈ rulesRegularExpressionLiteral at mem
    obtain rfl := List.mem_singleton.mp mem
    exact literal_shape d ih
  · trivial

theorem every_child
    (d : Chart.D c ρ rhs ts rest) (safe : Safe (d.forest.flatMap Node.span)) :
    ∀ n ∈ d.forest, Holds n := by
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
      have proof := infer_body mem sub check safe.1 (first safe.1)
      rw [e] at proof
      exact proof
    · exact second safe.2 n h

theorem source_text (ps : Source) : sourceText (input ps) = ps := Grammar.sourceText_input ps

theorem body_text {ts e cs ps} (h : Meaning .RegularExpressionLiteral ts cs)
    (body : bodyText (.production .RegularExpressionLiteral ts e cs) = some ps) :
    ps.flatMap chunk = ps := by
  obtain ⟨left,a,right,b,flags,xs,ys,qs,rfl,clean⟩ := h
  simp only [bodyText,literalText,lexicalLiteralText,source_text,bind,Option.bind,pure,
    guard,Option.map] at body
  by_cases a : (sourceText left == [47] && sourceText right == [47]) = true
  case neg => rw [ite_eq_right a] at body;contradiction
  rw [ite_eq_left a] at body
  by_cases b : (!qs.isEmpty && sourceText ts == [47] ++ qs ++ [47] ++ sourceText flags) = true
  case neg => rw [ite_eq_right b] at body;contradiction
  rw [ite_eq_left b] at body
  change some qs = some ps at body
  cases Option.some.inj body
  exact clean

variable {s flags : JSString}

private theorem safe_input {xs : Source} (ok : ∀ p ∈ xs, Simple p.val) : Safe (input xs) := by
  rw [Safe,spelling_pts,pts_input]
  intro x h
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact ok p m

theorem unchanged (valid : validFlags flags = true) (ok : Admits s.val)
    (lex : Escape.literal s flags) : s.val.flatMap emit = s.val := by
  obtain ⟨d,body,_⟩ := lex
  have goodFlags : Admits flags.val := by
    intro u mem
    have letters := List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 u mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at letters
    rcases letters with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Simple <;> decide
  have safe : Safe (d.forest.flatMap Node.span) := by
    have eq := d.forest_span
    rw [List.append_nil] at eq
    rw [eq]
    apply safe_input
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨by simp only [List.forall_mem_singleton];unfold Simple;decide,simple_points ok true⟩,by simp only [List.forall_mem_singleton];unfold Simple;decide⟩,simple_points goodFlags true⟩
  have head {ts} (x : Parse {} .RegularExpressionLiteral [] ts) :
      x.forest = [root x] ∧ ∃ e cs, root x = .production .RegularExpressionLiteral ts e cs := by
    cases x with
    | call _ _ _ _ next => cases next; exact ⟨by simp [Derivation.forest,root],_,_,rfl⟩
  obtain ⟨tree,e,cs,r⟩ := head d
  have h := every_child d safe (root d) (by rw [tree]; exact .head _)
  rw [r] at h body
  have eq := body_text h body
  have points := (decoded s.val).trans eq
  have round := congrArg (List.flatMap UTF16.encode) points
  simp only [List.flatMap_map,UTF16.scan_roundtrip] at round
  exact round.trans (roundtrip s)

end Ecma262.RegExp.Reader.Respell.Mixed.Printed
