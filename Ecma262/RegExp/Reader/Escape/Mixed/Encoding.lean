module

public import Ecma262.RegExp.Reader.Escape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Mixed
open Grammar UTF16
set_option maxRecDepth 4096

/-- Ordinary PatternCharacters together with '.', '^' and '$'. -/
def Simple (x : Nat) : Prop := x ∉ [92,42,43,63,40,41,91,93,123,125,124]

def Admits (xs : Units) : Prop := ∀ u ∈ xs, Simple u.val

def chunk (p : CodePoint) : Source :=
  match p.val with
  | 47 => [92,47]
  | 10 => [92,110]
  | 13 => [92,114]
  | 8232 => [92,117,50,48,50,56]
  | 8233 => [92,117,50,48,50,57]
  | _ => [p]

def emit (u : Unit16) : Units := (special u).getD [u]

theorem propose_eq {xs} (ok : Admits xs) : propose false xs = xs.flatMap emit := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have h := ok u (.head _)
    simp [Simple] at h
    have tail := ih (fun v mem => ok v (.tail _ mem))
    rw [List.flatMap_cons,← tail]
    cases us with
    | nil => simp [propose,emit]
    | cons v vs =>
      rw [propose,ite_eq_right h.1,ite_eq_right (show u.val ≠ 91 by grind),
        ite_eq_right (show u.val ≠ 93 by grind)]
      rfl

theorem chunk_same (p : CodePoint) (h : p.val ∉ [47,10,13,8232,8233]) : chunk p = [p] := by
  simp at h
  unfold chunk
  split <;> first | rfl | omega

theorem alternatives (u : Unit16) :
    u = 47 ∨ u = 10 ∨ u = 13 ∨ u = 8232 ∨ u = 8233 ∨
      (emit u = [u] ∧ chunk (single u) = [single u]) := by
  by_cases h : u.val ∈ [47,10,13,8232,8233]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h
    · exact .inl (Fin.ext h)
    · exact .inr (.inl (Fin.ext h))
    · exact .inr (.inr (.inl (Fin.ext h)))
    · exact .inr (.inr (.inr (.inl (Fin.ext h))))
    · exact .inr (.inr (.inr (.inr (.inl (Fin.ext h)))))
  simp at h
  right;right;right;right;right
  constructor
  · unfold emit special; split <;> first | rfl | omega
  · apply chunk_same
    change u.val ∉ _
    simp [h]

theorem single_emit (u : Unit16) : (emit u).map single = chunk (single u) := by
  rcases alternatives u with rfl|rfl|rfl|rfl|rfl|⟨x,y⟩
  all_goals first | rfl | (rw [x,y]; rfl)

theorem mapped (xs : Units) :
    (xs.flatMap emit).map single = (xs.map single).flatMap chunk := by
  induction xs with
  | nil => rfl
  | cons u xs ih => rw [List.flatMap_cons,List.map_append,single_emit,ih]; rfl

private theorem unchanged (u : Unit16) (high : 55296 ≤ u.val) : emit u = [u] := by
  unfold emit special
  split <;> first | rfl | omega

private theorem append_small {a b : Units} (small : ∀ u ∈ a, u.val < 128) :
    (scan (a ++ b)).map Read.point = a.map single ++ (scan b).map Read.point := by
  induction a with
  | nil => rfl
  | cons u a ih =>
    have no : ¬ lead u := by
      have lt := small u (.head _)
      unfold lead;omega
    have start (xs : Units) : scan (u :: xs) = readOne u :: scan xs := by
      cases xs with
      | nil => rfl
      | cons v vs => simp [scan,no]
    rw [List.cons_append,start,List.map_cons,ih (fun x m => small x (.tail _ m))]
    rfl

private theorem one_scan {u : Unit16} {xs : Units}
    (no : ∀ v tail, xs = v :: tail → ¬(lead u ∧ trail v)) :
    (scan ((u :: xs).flatMap emit)).map Read.point =
      chunk (single u) ++ (scan (xs.flatMap emit)).map Read.point := by
  rw [List.flatMap_cons,← single_emit]
  by_cases high : 55296 ≤ u.val
  · rw [unchanged u high]
    have step : scan (u :: xs.flatMap emit) = readOne u :: scan (xs.flatMap emit) := by
      cases xs with
      | nil => rfl
      | cons v tail =>
        have notPair := no v tail rfl
        rw [List.flatMap_cons]
        by_cases ok : 55296 ≤ v.val
        · rw [unchanged v ok,List.singleton_append,scan,dite_eq_right notPair]
        · have head : ∃ x rest, emit v ++ tail.flatMap emit = x :: rest ∧ ¬ trail x := by
            unfold emit special
            split
            all_goals refine ⟨_,_,rfl,?_⟩
            all_goals first | decide | (unfold trail;omega)
          obtain ⟨x,rest,eq,ne⟩ := head
          rw [eq,scan,dite_eq_right (fun h => ne h.2)]
    rw [List.singleton_append,step]
    rfl
  · rcases alternatives u with rfl|rfl|rfl|rfl|rfl|⟨eq,_⟩
    · exact append_small (by rw [show emit 47 = [92,47] from rfl]; simp;decide)
    · exact append_small (by rw [show emit 10 = [92,110] from rfl]; simp;decide)
    · exact append_small (by rw [show emit 13 = [92,114] from rfl]; simp;decide)
    · exact append_small (by rw [show emit 8232 = [92,117,50,48,50,56] from rfl]; simp;decide)
    · exact append_small (by rw [show emit 8233 = [92,117,50,48,50,57] from rfl]; simp;decide)
    have noLead : ¬ lead u := by unfold lead;omega
    rw [eq,List.singleton_append]
    cases xs.flatMap emit with
    | nil => rfl
    | cons v vs => rw [scan,dite_eq_right (fun h => noLead h.1)];rfl

/-- An escape cannot split an existing surrogate pair or create a new
one at either boundary. Unpaired source units survive verbatim. -/
theorem decoded (xs : Units) :
    (scan (xs.flatMap emit)).map Read.point = ((scan xs).map Read.point).flatMap chunk := by
  induction xs using scan.induct with
  | case1 => rfl
  | case2 u => exact one_scan (by intros; contradiction)
  | case3 u v tail yes ih =>
    have h : chunk (pair u v yes) = [pair u v yes] := by
      have hi : 65536 ≤ (pair u v yes).val := by unfold pair;simp;omega
      apply chunk_same
      simp;omega
    rw [List.flatMap_cons,List.flatMap_cons,unchanged u yes.1.1,unchanged v (by
      have := yes.2.1;omega),List.singleton_append,List.singleton_append,scan,dite_eq_left yes,
      scan,dite_eq_left yes,List.map_cons,List.map_cons,List.flatMap_cons,ih]
    change _ = chunk (pair u v yes) ++ _
    rw [h];rfl
  | case4 u v tail no ih =>
    rw [one_scan (by rintro _ _ eq; cases eq; exact no),scan,dite_eq_right no,
      List.map_cons,ih,List.flatMap_cons]
    rfl

def escaped (s : JSString) (fits : (s.val.flatMap emit).length < 2^53) : JSString :=
  ⟨s.val.flatMap emit,fits⟩

theorem expansion (xs : Units) : (xs.flatMap emit).length ≤ 6 * xs.length := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    have le : (emit u).length ≤ 6 := by
      rcases alternatives u with rfl|rfl|rfl|rfl|rfl|⟨eq,_⟩ <;> first | decide | (rw [eq];simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem text_escape {s : JSString} {fits} (unicode : Bool) :
    text (escaped s fits) unicode = (text s unicode).flatMap chunk := by
  cases unicode
  · exact mapped s.val
  · exact decoded s.val

theorem simple_points {s : JSString} (ok : Admits s.val) (unicode : Bool) :
    ∀ p ∈ text s unicode, Simple p.val := by
  cases unicode
  · intro p mem
    obtain ⟨u,member,rfl⟩ := List.mem_map.mp mem
    exact ok u member
  · change ∀ p ∈ (scan s.val).map Read.point, Simple p.val
    generalize s.val = xs at ok ⊢
    induction xs using scan.induct with
    | case1 => simp [scan]
    | case2 u =>
      intro p mem
      obtain rfl := List.mem_singleton.mp mem
      exact ok u (.head _)
    | case3 u v xs h ih =>
      intro p mem
      rw [scan,dite_eq_left h,List.map_cons] at mem
      rcases List.mem_cons.mp mem with rfl|tail
      · have hi : 65536 ≤ (pair u v h).val := by unfold pair; simp;omega
        change Simple (pair u v h).val
        simp [Simple];omega
      · exact ih (fun w m => ok w (.tail _ (.tail _ m))) p tail
    | case4 u v xs h ih =>
      intro p mem
      rw [scan,dite_eq_right h,List.map_cons] at mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact ok u (.head _)
      · exact ih (fun w m => ok w (.tail _ m)) p tail

theorem nonempty {s : JSString} (ne : s.val ≠ []) (unicode : Bool) : text s unicode ≠ [] := by
  cases unicode
  · simpa [text] using ne
  · change (scan s.val).map Read.point ≠ []
    generalize s.val = xs at ne ⊢
    cases xs with
    | nil => contradiction
    | cons u xs =>
      cases xs with
      | nil => simp [scan]
      | cons v xs => rw [scan]; split <;> simp

theorem suggested {s : JSString} (ok : Admits s.val) (ne : s.val ≠ []) (fits) :
    escaped s fits ∈ candidates s none := by
  apply List.mem_append_left
  have non : s.val.isEmpty = false := by simp [ne]
  rw [pointwise,non,propose_eq ok]
  refine List.mem_cons.mpr (.inr (List.mem_filterMap.mpr ⟨_,.head _,?_⟩))
  rw [fromUnits,dite_eq_left fits];rfl

open Printable

theorem append {f : Source → Prop} {xs ys : Source}
    (a : Sequence f xs) (b : Sequence f ys) : Sequence f (xs ++ ys) := by
  induction b with
  | nil => simpa using a
  | snoc _ last ih => rw [← List.append_assoc]; exact .snoc ih last

theorem weaken {xs} (start : Piece true xs) : Piece false xs := by
  cases start with
  | plain p x y _ => exact .plain p x y (by simp)
  | escaped p h => exact .escaped p h
  | bracket h => exact .bracket h

theorem body_more {xs ys} (a : Body xs) (b : Body ys) : Body (xs ++ ys) := by
  obtain ⟨x,tx,rfl,p,q⟩ := a
  obtain ⟨y,ty,rfl,r,s⟩ := b
  exact ⟨x,_,List.append_assoc ..,p,by rw [← List.append_assoc]; exact append (.snoc q (weaken r)) s⟩

theorem lexical_piece {p : CodePoint} (h : Simple p.val) : Body (chunk p) := by
  unfold chunk
  split
  · exact ⟨_,[],rfl,.escaped 47 (by decide),.nil⟩
  · exact ⟨_,[],rfl,.escaped 110 (by decide),.nil⟩
  · exact ⟨_,[],rfl,.escaped 114 (by decide),.nil⟩
  · refine ⟨_,[50,48,50,56],rfl,.escaped 117 (by decide),?_⟩
    exact .snoc (.snoc (.snoc (.snoc .nil (Piece.plain (first := false) 50 (by decide) (by decide) (by simp)))
      (Piece.plain (first := false) 48 (by decide) (by decide) (by simp))) (Piece.plain (first := false) 50 (by decide) (by decide) (by simp)))
      (Piece.plain (first := false) 56 (by decide) (by decide) (by simp))
  · refine ⟨_,[50,48,50,57],rfl,.escaped 117 (by decide),?_⟩
    exact .snoc (.snoc (.snoc (.snoc .nil (Piece.plain (first := false) 50 (by decide) (by decide) (by simp)))
      (Piece.plain (first := false) 48 (by decide) (by decide) (by simp))) (Piece.plain (first := false) 50 (by decide) (by decide) (by simp)))
      (Piece.plain (first := false) 57 (by decide) (by decide) (by simp))
  · simp [Simple] at h
    exact ⟨_,[],rfl,.plain p (by simp [NonTerminator]; grind) (by simp;grind)
      (by intro;grind),.nil⟩

theorem lexical_all {ps : Source} (ne : ps ≠ []) (ok : ∀ p ∈ ps, Simple p.val) :
    Body (ps.flatMap chunk) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.flatMap_cons]
    have head := lexical_piece (ok p (.head _))
    by_cases empty : ps = []
    · simpa [empty] using head
    · exact body_more head (ih empty (fun q m => ok q (.tail _ m)))

theorem lexical {s flags : JSString} (ok : Admits s.val) (ne : s.val ≠ []) (fits)
    (valid : validFlags flags = true) : Escape.literal (escaped s fits) flags := by
  apply Printable.lexical _ valid
  change Body (text (escaped s fits) true)
  rw [text_escape]
  exact lexical_all (nonempty ne true) (simple_points ok true)

end Ecma262.RegExp.Reader.Respell.Mixed
