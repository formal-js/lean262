module

public import Ecma262.Runtime.RegExpEscapeAudit.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open RegExp UTF16 RegExpPublic

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {recv : Value} {args : List Value}
    {s : JSString} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

private theorem append_one {p : CodePoint} {ps : List CodePoint} :
    spell first (p :: ps) = emit first p ++ spell false ps := by rw [spell,ordinary]

private theorem nul_length (m : Nat) (first : Bool) :
    (spell first ((scan (List.replicate m 0)).map Read.point)).length = m := by
  induction m generalizing first with
  | zero => rfl
  | succ m ih =>
    have read : scan (List.replicate (m+1) 0) = readOne 0 :: scan (List.replicate m 0) := by
      rw [List.replicate_succ]
      cases List.replicate m (0 : Unit16) <;> rfl
    rw [read,List.map_cons,append_one,List.length_append,ih]
    have one : (emit first (readOne 0).point).length = 1 := by cases first <;> rfl
    omega

def sample (n m : Nat) := List.replicate n (55296 : Unit16) ++ List.replicate m 0

/-- An arbitrary run of high surrogates followed by NULs. None of
these high surrogates can be paired with the next code unit. -/
theorem sample_length (n m : Nat) (first : Bool) :
    (spell first ((scan (sample n m)).map Read.point)).length = n * 6 + m := by
  induction n generalizing first with
  | zero => simpa only [sample,List.replicate_zero,List.nil_append,Nat.zero_mul,Nat.zero_add]
      using nul_length m first
  | succ n ih =>
    have read : scan (sample (n+1) m) = readOne 55296 :: scan (sample n m) := by
      unfold sample
      rw [List.replicate_succ,List.cons_append]
      cases n
      · cases m
        · rfl
        · rw [List.replicate_succ]; rfl
      · rw [List.replicate_succ]; rfl
    rw [read,List.map_cons,append_one,List.length_append,ih]
    have six : (emit first (readOne 55296).point).length = 6 := by
      rw [readOne,lone (u := 55296) (by decide)]; rfl
    omega

theorem sample_string (n m : Nat) (ok : n + m < 2^53) :
    ∃ s : JSString, s.val = sample n m ∧ s.val.length = n+m ∧
      (RegExp.escape s).length = n * 6 + m := by
  have len : (sample n m).length = n+m := by simp [sample]
  let str : JSString := ⟨sample n m,by rwa [len]⟩
  have same : spell true (stringToCodePoints str) = RegExp.escape str :=
    spelling_iff.mp ((escape_iff (c := {})).mpr rfl)
  exact ⟨str,rfl,len,by rw [←same]; exact sample_length ..⟩

/-- Exact threshold on input length for a guarantee of completion on
every UTF-16 input of that length, with arbitrary receivers and extras. -/
theorem guarantee (live : Installed r h) (n : Nat) (ok : n < 2^53) :
    (∀ s : JSString, s.val.length = n →
      ∃ f out, Runs dispatch h (publicCall r recv (.string s :: args)) f out) ↔
    n * 6 < 2^53 := by
  constructor
  · intro all
    obtain ⟨input,_,len,expansion⟩ := sample_string n 0 ok
    have bound := (completes live).mp (all input len)
    rwa [expansion,Nat.add_zero] at bound
  · intro low input length
    apply (completes live).mpr
    have upper := (size input).2
    rw [length] at upper
    exact Nat.lt_of_le_of_lt upper low

/-- At 2^53-1 output units an unpaired-surrogate run plus one NUL
still returns a String. The next NUL reaches 2^53. There is no prescribed
exception step in RegExp.escape for the unrepresentable concatenation. -/
theorem boundary (live : Installed r h) (recv : Value) (args : List Value) :
    ∃ small large result : JSString, large.val = small.val ++ [0] ∧
      result.val.length = 2^53-1 ∧ UTF16.wellFormed result = true ∧
      Runs dispatch h (publicCall r recv (.string small :: args)) h (.ok (.string result)) ∧
      (RegExp.escape large).length = 2^53 ∧
      ∀ last ans, ¬ Runs dispatch h (publicCall r recv (.string large :: args)) last ans := by
  let n : Nat := 2^53/6
  obtain ⟨small,one,_,sizeOne⟩ := sample_string n 1 (by decide)
  obtain ⟨large,two,_,sizeTwo⟩ := sample_string n 2 (by decide)
  have good : (RegExp.escape small).length = 2^53-1 := sizeOne.trans (by decide)
  have bad : (RegExp.escape large).length = 2^53 := sizeTwo.trans (by decide)
  let output : JSString := ⟨RegExp.escape small,by rw [good]; decide⟩
  have diff : large.val = small.val ++ [0] := by
    rw [one,two,sample,sample,List.append_assoc]
    rfl
  refine ⟨small,large,output,diff,good,well_formed (s := small) rfl,
    (success_iff live).mpr ⟨rfl,rfl⟩,bad,?_⟩
  intro last ans ran
  have smallBound := (completes live).mp ⟨last,ans,ran⟩
  rw [bad] at smallBound
  exact Nat.lt_irrefl _ smallBound

end Ecma262.Runtime.RegExpEscapeAudit
