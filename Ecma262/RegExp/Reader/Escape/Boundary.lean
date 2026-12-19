module

public import Ecma262.RegExp.Reader.Escape.Series
public import Ecma262.RegExp.Reader.Escape
public import Ecma262.Grammar.LexicalDeterminism.Trivia

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Respell.Slashes
open Grammar PatternGrammar

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def units (e : Bool) (n : Nat) : Units :=
  (List.replicate n (if e then [92,47] else [47])).flatten

theorem step (e : Bool) (n : Nat) :
    units e (n+1) = (if e then [92,47] else [47]) ++ units e n := by
  simp [units,List.replicate_succ]

theorem unit_length (e : Bool) (n : Nat) : (units e n).length = if e then 2*n else n := by
  induction n with
  | zero => cases e <;> rfl
  | succ n ih =>
    rw [step,List.length_append,ih]
    cases e <;> simp <;> omega

theorem points (e : Bool) (n : Nat) : (units e n).map UTF16.single = sequence e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : sequence e (n+1) = chunk e ++ sequence e n := by
      simp [sequence,List.replicate_succ]
    rw [step,List.map_append,ih,eq]
    cases e <;> rfl

private theorem single (xs : Units) :
    UTF16.scan (47 :: xs) = UTF16.readOne 47 :: UTF16.scan xs := by
  cases xs <;> rfl

theorem scanned (e : Bool) (n : Nat) :
    (UTF16.scan (units e n)).map UTF16.Read.point = sequence e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : sequence e (n+1) = chunk e ++ sequence e n := by
      simp [sequence,List.replicate_succ]
    rw [step,eq]
    cases e
    · change (UTF16.scan (47 :: units false n)).map _ = _
      rw [single,List.map_cons,ih]
      rfl
    · change (UTF16.readOne 92 :: UTF16.scan (47 :: units true n)).map _ = _
      rw [single,List.map_cons,List.map_cons,ih]
      rfl

def source (n : Nat) (h : n < 2^53) : JSString :=
  ⟨units false n,by rw [unit_length]; exact h⟩

def originalSlots (n : Nat) (h : n < 2^53) : Slots :=
  ⟨source n h,JSString.empty,pattern false n,false⟩

theorem available (n : Nat) (h : n < 2^53) : Ready (originalSlots n h) := by
  refine ⟨rfl,?_,compiles false n (originalSlots n h).record,[],?_⟩
  · change ParsePattern false ((units false n).map UTF16.single) false false (some (pattern false n))
    rw [points]
    exact parses false n
  · change captureNames (pattern false n) = some []
    rw [captureNames,names]
    rfl

theorem proposed (n : Nat) : propose false (units false n) = units true n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step,step true]
    cases n with
    | zero => rfl
    | succ n =>
      rw [step false] at ih ⊢
      exact congrArg (fun u => [92,47] ++ u) ih

theorem uniform_length (n : Nat) : (uniform (units false n)).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step]
    cases n with
    | zero => rfl
    | succ n =>
      rw [step false] at ih ⊢
      change (Escape.byteEscape 47 ++ uniform ([47] ++ units false n)).length = _
      rw [List.length_append,show (Escape.byteEscape 47).length = 4 from rfl]
      change (uniform ([47] ++ units false n)).length = _ at ih
      rw [ih]
      omega

theorem printable {n : Nat} (pos : 0 < n) : Printable.Body (sequence true n) := by
  cases n with
  | zero => contradiction
  | succ n =>
    have eq : sequence true (n+1) = [92,47] ++ sequence true n := by
      simp [sequence,List.replicate_succ,chunk]
    refine ⟨_,_,eq,.escaped 47 (by decide),?_⟩
    clear pos eq
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [snoc]
      exact .snoc ih (.escaped 47 (by decide))

def escaped (n : Nat) (h : 2*n < 2^53) : JSString :=
  ⟨units true n,by rw [unit_length]; exact h⟩

theorem aligned (n : Nat) (h : n < 2^53) :
    Aligned (originalSlots n h) (pattern true n) := by
  refine .inr (.inr ⟨(count false n).trans (count true n).symm,?_,.inl ⟨?_,?_⟩⟩)
  · change captureNames (pattern false n) = _
    rw [captureNames,captureNames,names,names]
    rfl
  · change (shape false (pattern false n)).isSome = _
    rw [shape_eq]; rfl
  · exact (shape_eq false n).trans (shape_eq true n).symm

theorem reachable (n : Nat) (h : n < 2^53) (pos : 0 < n) (fits : 2*n < 2^53) :
    CanDisplay (originalSlots n h) (escaped n fits) := by
  refine ⟨Printable.lexical ?_ rfl,pattern true n,?_,aligned n h⟩
  · change Printable.Body ((UTF16.scan (units true n)).map UTF16.Read.point)
    rw [scanned]
    exact printable pos
  · change ParsePattern false ((units true n).map UTF16.single) false false (some (pattern true n))
    rw [points]
    exact parses true n

theorem no_raw (n : Nat) (h : n < 2^53) (pos : 0 < n) :
    ¬ Escape.literal (source n h) JSString.empty := by
  rintro ⟨d,_⟩
  have body : UTF16.stringToCodePoints (source n h) = sequence false n := scanned false n
  rw [body] at d
  cases n with
  | zero => contradiction
  | succ n =>
    have eq : sequence false (n+1) = 47 :: sequence false n := by
      simp [sequence,List.replicate_succ,chunk]
    rw [eq] at d
    exact LexicalDeterminism.no_regexp (c := {}) (s := sequence false n ++ [47]) (rest := [])
      (.inr rfl) ⟨by simp [UTF16.stringToCodePoints,JSString.empty,UTF16.scan] at d; exact d⟩

/-- The precise extent of fresh pointwise display for a family of
valid, compiled BMP patterns. This does not rule out a semantically
equivalent shorter spelling using different regular expression syntax. -/
theorem pointwise_coverage (n : Nat) (h : n < 2^53) :
    (∃ s ∈ pointwise (source n h), CanDisplay (originalSlots n h) s) ↔ 2*n < 2^53 := by
  by_cases pos : 0 < n
  · have notNil : (units false n).isEmpty = false := by
      cases n with
      | zero => contradiction
      | succ n => rw [step]; rfl
    have suggestions : pointwise (source n h) = source n h ::
        [units true n,uniform (units false n)].filterMap fromUnits := by
      rw [pointwise,source]
      simp only [notNil,Bool.false_eq_true,↓reduceIte,proposed]
    rw [suggestions]
    constructor
    · rintro ⟨s,mem,ok⟩
      rcases List.mem_cons.mp mem with rfl|other
      · exact False.elim (no_raw n h pos ok.1)
      obtain ⟨xs,xsMem,eq⟩ := List.mem_filterMap.mp other
      have size : xs.length < 2^53 := by
        rw [fromUnits] at eq
        split at eq <;> first | assumption | contradiction
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xsMem
      rcases xsMem with rfl|rfl
      · rw [unit_length] at size; exact size
      · rw [uniform_length] at size; omega
    · intro size
      refine ⟨escaped n size,List.mem_cons.mpr (.inr (List.mem_filterMap.mpr
        ⟨units true n,.head _,?_⟩)),reachable n h pos size⟩
      rw [fromUnits,dite_eq_left (show (units true n).length < 2^53 by rw [unit_length]; exact size)]
      rfl
  · have eq : n = 0 := by omega
    subst n
    exact ⟨fun _ => by decide, fun _ => ⟨emptyGroup,.tail _ (.head _),
       canDisplay_empty (available 0 h) rfl⟩⟩

end Ecma262.RegExp.Reader.Respell.Slashes
