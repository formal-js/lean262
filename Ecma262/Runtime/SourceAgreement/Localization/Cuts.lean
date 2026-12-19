module

public import Ecma262.Runtime.SourceAgreement.Localization.Edges

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Layouts
open Grammar LexicalAudit Parens

private theorem wrapped (m : r ∈ productions c .Arguments)
    (d : Derivation c (productions c) env r.rhs ts rest) :
    Wrapped (d.forest.flatMap Node.span) := by
  change r ∈ rulesArguments at m
  simp only [rulesArguments,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases d with
    | word l d => cases d with
      | word r d => cases d;exact ⟨_,[],_,rfl,l,r,rfl⟩
  · cases d with
    | word l d => cases d with
      | @call _ _ _ _ part _ _ _ mem _ sub _ d =>
        have ok := balanced_rule (nt := .ArgumentList) rfl mem sub 0
        cases d with
        | skip d => cases d with
          | word r d => cases d;exact ⟨_,_,_,rfl,l,r,ok⟩
        | take d => cases d with
          | @word _ _ _ _ _ t comma d => cases d with
            | word r d =>
              cases d
              refine ⟨_,part ++ [t],_,?_,l,r,?_⟩
              · simp [Derivation.forest,Node.span]
              · rw [walk_append,ok]
                simp only [Option.bind_some,walk,comma];rfl

private theorem parens (h : Fits c env [.call .Arguments args] xs) :
    Wrapped (xs.flatMap Node.span) := by
  cases h with
  | call _ lic endRow =>
    cases endRow
    obtain ⟨_,m,_,_,d,rfl⟩ := lic
    have w := wrapped m d
    rw [List.append_cancel_right d.forest_span] at w
    simpa [Node.span] using w

private theorem balance (syn : syntactic nt = true) (lic : Licensed c nt env part rest xs) :
    walk 0 part = some 0 := by
  obtain ⟨_,m,_,_,d,_⟩ := lic
  exact balanced_rule syn m d 0

def Close (ts : Stream) := ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = [41]

private theorem headWord (h : Fits c env (.word word :: body) xs) :
    ∃ t tail, xs.flatMap Node.span = t :: tail ∧ t.text.map Fin.val = word := by
  cases h with
  | word _ _ => exact ⟨_,_,rfl,rfl⟩

private theorem first (h : Close ts) (eq : ts = extra ++ suffix)
    (ok : walk 0 extra = some 0) : extra = [] := by
  obtain ⟨t,tail,rfl,right⟩ := h
  cases extra with
  | nil => rfl
  | cons x xs =>
    cases (List.cons.inj eq).1
    rw [walk,right] at ok
    contradiction

theorem close_unique (a : walk 0 l = some 0) (b : walk 0 r = some 0)
    (x : Close xs) (y : Close ys) (eq : l ++ xs = r ++ ys) : l = r := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩|⟨extra,rfl,h⟩
  · rw [walk_append,a] at b
    rw [first x h b,List.append_nil]
  · rw [walk_append,b] at a
    rw [first y h a,List.append_nil]

def barrier : List Atom → Bool
  | .word [41] :: _ | [.call .Arguments _] => true
  | _ => false

private theorem barrier_def (h : barrier slots = true) :
    (∃ tail, slots = .word [41] :: tail) ∨ (∃ args, slots = [.call .Arguments args]) := by
  unfold barrier at h
  split at h
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · contradiction

theorem split (p : Fits c env slots xs) (q : Fits c env slots ys)
    (h : barrier slots = true)
    (a : walk 0 l = some 0) (b : walk 0 r = some 0)
    (eq : l ++ xs.flatMap Node.span = r ++ ys.flatMap Node.span) : l = r := by
  rcases barrier_def h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact close_unique a b (headWord p) (headWord q) eq
  · exact (split_unique a b (parens p) (parens q) eq).1

def anchored (c : Config) : List Atom → Bool
  | [] => true
  | a :: rest =>
    (!variablePart c a || fixed c rest || barrier rest) && anchored c rest

theorem equalWidths (p : Fits c env slots xs) (q : Fits c env slots ys)
    (ok : anchored c slots = true)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : xs.map width = ys.map width := by
  induction p generalizing ys with
  | done => cases q;rfl
  | word t _ ih =>
    generalize e : t.text.map Fin.val = word at q
    cases q with
    | word _ other =>
      have tails := (List.cons.inj eq).2
      exact congrArg (List.cons 1) (ih other (Bool.and_eq_true_iff.mp ok).2 tails)
  | token _ ih =>
    cases q with
    | token t =>
      have tails := (List.cons.inj eq).2
      exact congrArg (List.cons 1) (ih t (Bool.and_eq_true_iff.mp ok).2 tails)
  | @call nt _ a _ _ _ _ syn p more ih =>
    cases q with
    | @call _ _ b _ _ _ _ _ q tail =>
      rw [List.flatMap_cons,List.flatMap_cons,Node.span,Node.span] at eq
      obtain ⟨cut,next⟩ := Bool.and_eq_true_iff.mp ok
      have same : a = b := by
        rcases Bool.or_eq_true_iff.mp cut with left|right
        · rcases Bool.or_eq_true_iff.mp left with h|h
          · simp [variablePart] at h
            exact (List.append_inj eq ((p.width_one h).trans (q.width_one h).symm)).1
          · exact (List.append_inj' eq ((more.exactWidth h).trans (tail.exactWidth h).symm)).1
        · exact split more tail right (balance syn p) (balance syn q) eq
      subst b
      exact congrArg (List.cons a.length) (ih tail next (List.append_cancel_left eq))



def possibleSites (c : Config) (n : Nat) :=
  (suspects c n).filter fun nt =>
    branches c n (rows c nt) || !((rows c nt).all (anchored c))

/-- A candidate must exhibit a real choice between two compatible
layouts, or one common layout with a split not fixed by unit widths
and the parenthesis barriers. -/
def Site (c : Config) (n : Nat) (w : Stream) :=
  ∃ nt ∈ possibleSites c n, ∃ env ts rest xs ys,
    Interval w (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ∃ x ∈ rows c nt, ∃ y ∈ rows c nt,
      Fits c env x xs ∧ Fits c env y ys ∧
      ((x ≠ y ∧ conflict c n x y = true) ∨
        (x = y ∧ anchored c x = false ∧ xs.map width ≠ ys.map width))

theorem site (h : SyntaxFork c w) (n : Nat) : Site c n w := by
  obtain ⟨nt,mem,_,_,_,_,_,region,p,q,diff⟩ := narrow h n
  have syn := syntactic_member (List.mem_filter.mp (List.mem_filter.mp mem).1).1
  obtain ⟨x,l,a⟩ := layout syn p
  obtain ⟨y,r,b⟩ := layout syn q
  have eq := p.span.trans q.span.symm
  by_cases equal : x = y
  · subst y
    have ne := diff.resolve_left (fun z => z.2 (a.tags.trans b.tags.symm))
    have fail : anchored c x = false :=
      Bool.eq_false_iff.mpr fun good => ne.2.2 (equalWidths a b good eq)
    have bad : (rows c nt).all (anchored c) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have pass := List.all_eq_true.mp yes x l
      exact Bool.noConfusion (fail.symm.trans pass)
    refine ⟨nt,List.mem_filter.mpr ⟨mem,?_⟩,_,_,_,_,_,region,p,q,x,l,x,r,a,b,.inr ⟨rfl,fail,ne.2.2⟩⟩
    simp [bad]
  · have branches_ : branches c n (rows c nt) = true := by
      cases checked : branches c n (rows c nt)
      · exact (equal (unique_branch checked l r a b eq)).elim
      · rfl
    refine ⟨nt,List.mem_filter.mpr ⟨mem,?_⟩,_,_,_,_,_,region,p,q,x,l,y,r,a,b,
      .inl ⟨equal,conflict_of n a b eq⟩⟩
    simp [branches_]

open SourceCode SourceRejection

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n, Site (entry.config f) n tokens := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := syntax_disagreement h
  exact ⟨_,_,_,_,lex,p,site bad⟩

end Ecma262.Runtime.SourceAgreement.Localization.Layouts
