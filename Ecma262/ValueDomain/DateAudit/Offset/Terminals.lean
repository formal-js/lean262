module

public import Ecma262.Grammar.StringNumeric.SignedInteger
public import Ecma262.TimeZone

@[expose] public section

/-!
The UTCOffset runtime grammar (draft lines 34694–34739). These lemmas
use the generated productions, including the one-terminal alternatives
20, 21, 22 and 23 and all nine TemporalDecimalFraction productions.
-/

namespace Ecma262.ValueDomain.DateAudit.Offset
open Grammar Grammar.StringNumeric TimeZone

def Pair (limit : Nat) (xs : List Nat) :=
  DecimalMV.Valid xs ∧ xs.length = 2 ∧ DecimalMV.value xs < limit

theorem pair_iff (n a b : Nat) :
    Pair n [a,b] ↔ (48 ≤ a ∧ a ≤ 57) ∧ (48 ≤ b ∧ b ≤ 57) ∧ (a-48)*10 + (b-48) < n := by
  simp [Pair,DecimalMV.Valid,DecimalMV.value,Nat.mul_comm, and_assoc]

theorem Pair.codes {n : Nat} (h : Pair n xs) :
    ∃ a b, xs = [a,b] ∧ 48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 ∧ (a-48)*10 + (b-48) < n := by
  have len := h.2.1
  match xs with
  | [] | [_] | _::_::_::_ => simp at len
  | [a,b] =>
    exact ⟨a,b,rfl,by have := (pair_iff ..).mp h;omega⟩

theorem single_sound {codes : List Nat} (h : Child nt node)
    (eq : productions {} nt = codes.map charRule) :
    ∃ c, node.text = [c] ∧ c ∈ codes := by
  obtain ⟨r,m,_,ns,rfl,ok⟩ := h
  rw [eq] at m
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  exact ⟨c,(tree_text _ _).trans ok.literal,hc⟩

theorem single_reads {codes : List Nat} (eq : productions {} nt = codes.map charRule) (h : c ∈ codes)
    (small : c < 1114112) : Reads nt [c] := by
  refine Reads.always (rhs := [.chars [c]]) ?_ ?_
  · rw [eq]
    exact List.mem_map.mpr ⟨c,h,rfl⟩
  · exact Accepts.chars [c] (by simpa) .done

def tensRule (c : Nat) : Rule := ⟨[],[.chars [c],.call .DecimalDigit []],.always⟩

theorem tens_sound (h : Observed (tensRule c).rhs ns) :
    ∃ d, ns.flatMap Node.text = [c,d] ∧ 48 ≤ d ∧ d ≤ 57 := by
  obtain ⟨ts,tail,rfl,t,rest⟩ := h.chars
  obtain ⟨d,rfl,hd⟩ := rest.only no_args
  obtain ⟨a,eq,lt⟩ := digit_sound .dec hd
  exact ⟨a,by simp [Node.text,Node.span,t] at eq ⊢;exact eq,(decimal_test _).mp lt⟩

theorem tens_reads (m : tensRule c ∈ productions {} nt) (small : c < 1114112)
    (digit : 48 ≤ d ∧ d ≤ 57) : Reads nt [c,d] := by
  exact Reads.always m (Accepts.chars [c] (by simpa)
    ((digit_reads .dec ((decimal_test _).mpr digit)).asArg no_args))

theorem hour_sound (ok : Child .Hour node) : Pair 24 node.text := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change r ∈ [48,49].map tensRule ++ [48,49,50,51].map (fun d => Rule.mk [] [.chars [50,d]] .always) at m
  rw [tree_text]
  rcases List.mem_append.mp m with tens | last
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tens
    obtain ⟨d,eq,hd⟩ := tens_sound h
    rw [eq,pair_iff]
    simp at hc
    omega
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp last
    rw [h.literal,pair_iff]
    simp at hd
    omega

theorem hour_reads (h : Pair 24 xs) : Reads .Hour xs := by
  obtain ⟨a,b,rfl,ha,ma,hb,mb,lt⟩ := h.codes
  by_cases small : a < 50
  · apply tens_reads _ (by omega) ⟨hb,mb⟩
    change _ ∈ rulesHour
    rcases show a=48 ∨ a=49 by omega with rfl|rfl
    · exact .head _
    · exact .tail _ (.head _)
  have eq : a = 50 := by omega
  subst a
  refine Reads.always (rhs := [.chars [50,b]]) ?_ (Accepts.chars [50,b] ?_ .done)
  · change _ ∈ [48,49].map tensRule ++ [48,49,50,51].map (fun d => Rule.mk [] [.chars [50,d]] .always)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨b,by simp;omega,rfl⟩)
  · simp;omega

theorem minute_sound (ok : Child .MinuteSecond node) : Pair 60 node.text := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change r ∈ [48,49,50,51,52,53].map tensRule at m
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,eq,hd⟩ := tens_sound h
  rw [tree_text,eq,pair_iff]
  simp at hc
  omega

theorem minute_reads (h : Pair 60 xs) : Reads .MinuteSecond xs := by
  obtain ⟨a,b,rfl,ha,ma,hb,mb,lt⟩ := h.codes
  apply tens_reads _ (by omega) ⟨hb,mb⟩
  change _ ∈ [48,49,50,51,52,53].map tensRule
  exact List.mem_map.mpr ⟨a,by simp;omega,rfl⟩

def digits (n : Nat) : List Atom := List.replicate n (.call .DecimalDigit [])

theorem digits_sound (h : Observed (digits n) ns) :
    DecimalMV.Valid (ns.flatMap Node.text) ∧ (ns.flatMap Node.text).length = n := by
  induction n generalizing ns with
  | zero => simp [Observed.done h,DecimalMV.Valid]
  | succ n ih =>
    rw [digits,List.replicate_succ] at h
    obtain ⟨d,tail,rfl,hd,hn⟩ := h.call no_args
    obtain ⟨c,hc,lt⟩ := digit_sound .dec hd
    obtain ⟨valid,len⟩ := ih hn
    simp only [List.flatMap_cons,hc,List.cons_append,List.nil_append,List.length_cons,len,and_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | t
    · exact (decimal_test _).mp lt
    exact valid x t

theorem digits_reads (h : DecimalMV.Valid ds) : Accepts (digits ds.length) ds := by
  induction ds with
  | nil => exact .done
  | cons d ds ih =>
    rw [List.length_cons,digits,List.replicate_succ]
    exact (digit_reads .dec ((decimal_test _).mpr (h d (by simp)))).cons no_args
      (ih (fun c hc => h c (by simp [hc])))

def fractionRule (n : Nat) : Rule := ⟨[],.call .TemporalDecimalSeparator [] :: digits n,.always⟩

def Fraction (xs : List Nat) :=
  ∃ sep ds, xs = sep::ds ∧ (sep = 46 ∨ sep = 44) ∧ 1 ≤ ds.length ∧
    ds.length ≤ 9 ∧ DecimalMV.Valid ds

theorem widths (n : Nat) : n ∈ [1,2,3,4,5,6,7,8,9] ↔ 1 ≤ n ∧ n ≤ 9 := by simp;omega

theorem fraction_sound (ok : Child .TemporalDecimalFraction node) : Fraction node.text := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change r ∈ [1,2,3,4,5,6,7,8,9].map fractionRule at m
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp m
  obtain ⟨sep,tail,rfl,hs,ht⟩ := h.call no_args
  obtain ⟨c,hc,good⟩ := single_sound (codes := [46,44]) hs rfl
  obtain ⟨valid,len⟩ := digits_sound ht
  have := (widths n).mp hn
  exact ⟨c,_,by simp [tree_text,hc],by simpa using good,by omega,by omega,valid⟩

theorem fraction_reads (h : Fraction xs) : Reads .TemporalDecimalFraction xs := by
  obtain ⟨sep,ds,rfl,hs,lo,hi,valid⟩ := h
  refine Reads.always (rhs := (fractionRule ds.length).rhs) ?_ ?_
  · change _ ∈ [1,2,3,4,5,6,7,8,9].map fractionRule
    exact List.mem_map.mpr ⟨_,(widths _).mpr ⟨lo,hi⟩,rfl⟩
  exact (single_reads (nt := .TemporalDecimalSeparator) (codes := [46,44]) (c := sep) rfl
    (by simpa using hs) (by omega)).cons no_args (digits_reads valid)

end Ecma262.ValueDomain.DateAudit.Offset
