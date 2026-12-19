module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteInverse

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar RegExp.Escape Reader.Respell Reader.Respell.Mixed Reader.UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def Flat (xs : Source) := ∀ p ∈ xs, Simple p.val
def Clear (xs : Source) := ∀ p ∈ xs, p.val ∉ [47,10,13,8232,8233]

variable {xs ys : Source} {s : JSString}

private theorem onlySmall {p : CodePoint} {u : Unit16} (h : u ∈ UTF16.encode p) (small : u.val < 55296) :
    p.val = u.val := by
  unfold UTF16.encode at h
  split at h
  · cases List.mem_singleton.mp h;rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp at small <;> omega

private theorem admissible (flat : Flat xs) : Admits (xs.flatMap UTF16.encode) := by
  intro u m
  obtain ⟨p,mem,h⟩ := List.mem_flatMap.mp m
  by_cases small : u.val < 55296
  · rw [← onlySmall h small];exact flat p mem
  simp [Simple];omega

private theorem unchanged {u : Unit16} (clear : Clear ys) (mem : u ∈ ys.flatMap UTF16.encode) :
    special u = none := by
  obtain ⟨p,m,h⟩ := List.mem_flatMap.mp mem
  have ok : u.val ∉ [47,10,13,8232,8233] := by
    by_cases small : u.val < 55296
    · rw [← onlySmall h small];exact clear p m
    simp;omega
  simp at ok
  unfold Respell.special
  split <;> first | rfl | omega

private theorem suffixPropose (us : Units) (ok : ∀ u ∈ us, special u = none) (inside : Bool) :
    propose inside us = us.flatMap emit := by
  induction inside,us using propose.induct with
  | case1 => rfl
  | case2 _ u => simp [propose,emit]
  | case3 _ u v tail esc ih =>
    rw [propose,ite_eq_left esc,ok v (.tail _ (.head _)),List.flatMap_cons,List.flatMap_cons,
      ih (fun w m => ok w (.tail _ (.tail _ m)))]
    rw [emit,emit,ok u (.head _),ok v (.tail _ (.head _))]
    rfl
  | case4 _ u v tail no _ ih =>
    rw [propose,ite_eq_right no]
    simp only [List.flatMap_cons,emit,ok u (.head _),Option.getD_none,ite_self]
    exact congrArg (List.cons u) (ih (fun w m => ok w (.tail _ m)))

private theorem propose_prefix {us vs : Units} (flat : Admits us) (ok : ∀ u ∈ vs, special u = none) :
    propose false (us ++ 124 :: vs) = (us ++ 124 :: vs).flatMap emit := by
  induction us with
  | nil =>
    exact suffixPropose (124 :: vs) (fun u m => by
      rcases List.mem_cons.mp m with rfl|h
      · rfl
      exact ok u h) false
  | cons u us ih =>
    have h := flat u (.head _)
    simp [Simple] at h
    have step := ih (fun v m => flat v (.tail _ m))
    rw [List.cons_append,List.flatMap_cons,← step]
    cases us <;> simp only [List.nil_append,List.cons_append] <;>
      rw [propose,ite_eq_right h.1,ite_eq_right (show u.val ≠ 91 by grind),
        ite_eq_right (show u.val ≠ 93 by grind)] <;> rfl

theorem position (eq : UTF16.stringToCodePoints s = xs ++ 124 :: ys)
    (flat : Flat xs) (clear : Clear ys) (fits : (s.val.flatMap emit).length < 2^53) :
    ∃ tail, candidates s none = s :: escaped s fits :: tail := by
  have original := roundtrip s
  rw [eq,List.flatMap_append,List.flatMap_cons] at original
  change xs.flatMap UTF16.encode ++ 124 :: ys.flatMap UTF16.encode = s.val at original
  have next : propose false s.val = s.val.flatMap emit := by
    rw [← original];exact propose_prefix (admissible flat) (fun _ m => unchanged clear m)
  have ne : s.val.isEmpty = false := by rw [← original];simp
  rw [candidates,pointwise,ne,next]
  simp only [Bool.false_eq_true,↓reduceIte,List.filterMap_cons]
  rw [fromUnits,dite_eq_left fits]
  exact ⟨_,rfl⟩

theorem text_after (eq : UTF16.stringToCodePoints s = xs ++ 124 :: ys)
    (clear : Clear ys) (fits : (s.val.flatMap emit).length < 2^53) :
    UTF16.stringToCodePoints (escaped s fits) = xs.flatMap chunk ++ 124 :: ys := by
  have same : ys.flatMap chunk = ys := by
    clear eq
    induction ys with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,chunk_same p (clear p (.head _)),ih (fun q m => clear q (.tail _ m))]
      rfl
  change ((UTF16.scan (s.val.flatMap emit)).map UTF16.Read.point) = _
  rw [Mixed.decoded,show (UTF16.scan s.val).map UTF16.Read.point = _ from eq,
    List.flatMap_append,List.flatMap_cons,same]
  rfl



private theorem flat_advance (p : CodePoint) (h : Simple p.val) {st : State}
    (start : st = .first ∨ st = .outside) : advance st p.val = .outside := by
  simp [Simple] at h
  rcases start with rfl|rfl <;> simp [advance,h]

theorem unprintable (flat : Flat xs) (bad : ¬ Clear xs) :
    ¬visible (xs ++ 124 :: ys) = true := by
  intro yes
  apply bad
  suffices clear : ∀ st, st = State.first ∨ st = .outside →
      good st ((xs ++ 124 :: ys).map Fin.val) = true → Clear xs from
    clear _ (.inl rfl) (Bool.and_eq_true_iff.mp yes).2
  clear bad yes
  induction xs with
  | nil => simp [Clear]
  | cons p ps ih =>
    intro st start ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have single : p.val ∉ [47,10,13,8232,8233] := by
      change allowed st p.val = true at head
      rcases start with rfl|rfl <;> simp [allowed] at head ⊢ <;> grind
    have next := ih (fun q m => flat q (.tail _ m)) _ (.inr (flat_advance p (flat p (.head _)) start)) tail
    intro q m
    rcases List.mem_cons.mp m with rfl|h
    · exact single
    exact next _ h

private theorem chunk_valid (p : CodePoint) (simple : Simple p.val) {st : State}
    (start : st = .first ∨ st = .outside) : Valid st ((chunk p).map Fin.val) .outside := by
  by_cases h : p.val ∈ [47,10,13,8232,8233]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    obtain ⟨p,_⟩ := p
    dsimp only at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rcases start with rfl|rfl <;> exact ⟨rfl,rfl⟩
  rw [chunk_same p h]
  refine ⟨?_,flat_advance p simple start⟩
  simp at h
  simp [good,allowed,h]

theorem printable (flat : Flat xs) (clear : Clear ys) :
    visible (xs.flatMap chunk ++ 124 :: ys) := by
  refine Bool.and_eq_true_iff.mpr ⟨by simp,?_⟩
  suffices pass : ∀ st, st = State.first ∨ st = .outside →
      good st ((xs.flatMap chunk ++ 124 :: ys).map Fin.val) = true from pass _ (.inl rfl)
  induction xs with
  | nil =>
    rintro _ (rfl|rfl)
    · exact (Bool.and_eq_true_iff.mp (no_delimiters (xs := 124 :: ys) (by simp)
        (by intro q m;rcases List.mem_cons.mp m with rfl|t;decide;exact clear _ t))).2
    · have h := no_delimiters (xs := 124 :: ys) (by simp)
        (by intro q m;rcases List.mem_cons.mp m with rfl|t;decide;exact clear _ t)
      exact (Bool.and_eq_true_iff.mp h).2
  | cons p ps ih =>
    intro st start
    have yes := chunk_valid p (flat p (.head _)) start
    rw [List.flatMap_cons,List.append_assoc,List.map_append,good_append,yes.1,yes.2]
    exact ih (fun q m => flat q (.tail _ m)) _ (.inr rfl)

end Ecma262.RegExp.Reader.UnicodeRewrite
