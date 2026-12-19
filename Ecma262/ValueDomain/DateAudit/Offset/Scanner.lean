module

public import Ecma262.ValueDomain.DateAudit.Offset.Grammar

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Offset
open Grammar Grammar.StringNumeric TimeZone

def padded (xs : List Nat) := (xs ++ List.replicate 9 48).take 9

theorem padded_valid (h : DecimalMV.Valid ds) :
    DecimalMV.Valid (padded ds) ∧ (padded ds).length = 9 := by
  refine ⟨?_,by simp [padded]⟩
  intro x hx
  rcases List.mem_append.mp (List.mem_of_mem_take hx) with orig | pad
  · exact h x orig
  simp at pad;omega

theorem edges (n a b : Nat) :
    (∃ m, twoDigits n a b = some m) ↔ Pair n [a,b] := by
  rw [pair_iff]
  simp only [twoDigits,guard]
  split
  · simp only [Option.bind_eq_bind]
    split <;> simp <;> omega
  · simp [failure];omega

theorem pair_num (ok : Pair n [a,b]) :
    ∃ m, twoDigits n a b = some m ∧ m.val = DecimalMV.value [a,b] := by
  obtain ⟨⟨ha,ma⟩,⟨hb,mb⟩,lt⟩ := (pair_iff ..).mp ok
  exact ⟨⟨_,lt⟩,by simp [twoDigits,guard,ha,ma,hb,mb,lt],
    by simp [DecimalMV.value,Nat.mul_comm]⟩

def nsDigits : List Nat → List Nat
  | [] => []
  | _ :: ds => padded ds

theorem fraction_num (ok : xs = [] ∨ Fraction xs) :
    ∃ m, fractionalPart xs = some m ∧ m.val = DecimalMV.value (nsDigits xs) := by
  rcases ok with rfl|⟨s,ds,rfl,hs,lo,hi,h⟩
  · exact ⟨0,rfl,rfl⟩
  obtain ⟨valid,len⟩ := padded_valid h
  have bound := DecimalMV.value_lt _ valid
  rw [len] at bound
  have read := read_decimal _ valid (by intro bad;rw [bad] at len;contradiction)
  exact ⟨⟨_,bound⟩,by
    simp only [fractionalPart,guard,hs,lo,hi,and_self,ite_true,Option.bind_eq_bind]
    unfold padded at read
    rw [read]
    simp only [Option.bind_some]
    exact dite_eq_left bound,rfl⟩

theorem fraction_ok (h : fractionalPart xs = some n) : xs = [] ∨ Fraction xs := by
  cases xs with
  | nil => exact .inl rfl
  | cons c ds =>
    simp only [fractionalPart,guard] at h
    split at h
    next ok =>
      refine .inr ⟨c,ds,rfl,ok.1,ok.2.1,ok.2.2,?_⟩
      have p : ∃ v, NumericText.readDigits decimal (padded ds) = some v := by
        cases eq : NumericText.readDigits decimal (padded ds) with
        | some v => exact ⟨v,rfl⟩
        | none => unfold padded at eq;rw [eq] at h;contradiction
      have valid := ((read_iff ..).mp p).2
      intro x hx
      apply (decimal_test x).mp
      apply valid
      unfold padded
      rw [List.take_append,List.take_of_length_le ok.2.2]
      exact List.mem_append_left _ hx
    · contradiction

theorem after (e : Bool) (xs : List Nat) :
    afterSeparator e (sep e ++ xs) = some xs := by cases e <;> rfl

theorem before (eq : afterSeparator e xs = some ys) : xs = sep e ++ ys := by
  cases e with
  | false => exact Option.some.inj eq
  | true =>
    match xs with
    | [] => contradiction
    | x :: xs =>
      by_cases h : x = 58
      · subst x;exact congrArg (List.cons 58) (Option.some.inj eq)
      · simp [afterSeparator,h] at eq

/-- Every successful run determines a spelling in the grammar, including
the agreement of both TimeSeparator instances. -/
theorem recognized {s : JSString} (h : parseOffset s = some value) :
    ∃ p : Pieces, p.valid ∧ s.val.map Fin.val = p.text := by
  unfold parseOffset at h
  generalize s.val.map Fin.val = xs at *
  match xs with
  | [] | [_] | [_,_] => contradiction
  | c :: a :: b :: rest =>
    simp only [guard,Option.bind_eq_bind] at h
    split at h
    next sign =>
      cases eh : twoDigits 24 a b with
      | none => rw [eh] at h;contradiction
      | some hour =>
        rw [eh] at h
        have hh := (edges ..).mp ⟨_,eh⟩
        by_cases empty : rest = []
        · exact ⟨⟨c,[a,b],.hours⟩,⟨sign,hh,trivial⟩,by rw [empty];rfl⟩
        let e := rest.head? == some 58
        have ne : rest.isEmpty = false := by simpa using empty
        simp only [ne,Bool.false_eq_true,ite_false,Option.bind_some] at h
        cases ea : afterSeparator e rest with
        | none => rw [ea] at h;contradiction
        | some ms =>
          rw [ea] at h
          match ms with
          | [] | [_] => contradiction
          | x::y::more =>
            have front := before ea
            cases em : twoDigits 60 x y with
            | none => simp only [Option.bind_some,em] at h;contradiction
            | some m =>
              have hm := (edges ..).mp ⟨_,em⟩
              by_cases last : more = []
              · exact ⟨⟨c,[a,b],.minutes e [x,y]⟩,⟨sign,hh,hm⟩,by rw [front,last];rfl⟩
              have ns : more.isEmpty = false := by simpa using last
              simp only [Option.bind_some,em,ns,Bool.false_eq_true,ite_false] at h
              cases eu : afterSeparator e more with
              | none => rw [eu] at h;contradiction
              | some ss =>
                rw [eu] at h
                match ss with
                | [] | [_] => contradiction
                | u::v::frac =>
                  cases es : twoDigits 60 u v with
                  | none => simp only [Option.bind_some,es] at h;contradiction
                  | some sec =>
                    have hs := (edges ..).mp ⟨_,es⟩
                    cases ef : fractionalPart frac with
                    | none => simp only [Option.bind_some,es,ef] at h;contradiction
                    | some nano =>
                      exact ⟨⟨c,[a,b],.seconds e [x,y] [u,v] frac⟩,
                        ⟨sign,hh,hm,hs,fraction_ok ef⟩,by
                          rw [front,before eu]
                          simp [Pieces.text,Tail.render]⟩
    · contradiction

def Tail.mins : Tail → List Nat
  | .hours => []
  | .minutes _ m | .seconds _ m .. => m

def Tail.secs : Tail → List Nat
  | .seconds _ _ s _ => s
  | _ => []

def Tail.fraction : Tail → List Nat
  | .seconds _ _ _ f => f
  | _ => []

def Pieces.amount (p : Pieces) : Int :=
  Number.signed (p.sign == 45) (((DecimalMV.value p.hour * 60 + DecimalMV.value p.tail.mins) *
    60 + DecimalMV.value p.tail.secs) * 1000000000 + DecimalMV.value (nsDigits p.tail.fraction))

theorem nonempty (e : Bool) (x y : Nat) (xs : List Nat) :
    (sep e ++ x::y::xs).isEmpty = false := by cases e <;> rfl

theorem identify (e : Bool) (x : Nat) (lt : x ≤ 57) :
    ((sep e).head?.getD x == 58) = e := by
  cases e
  · simp [sep];omega
  rfl

theorem scanned {s : JSString} {p : Pieces} (h : p.valid) (spell : s.val.map Fin.val = p.text) :
    parseTimeZoneOffsetString s = some p.amount := by
  obtain ⟨c,hour,tail⟩ := p
  change (c = 43 ∨ c = 45) ∧ Pair 24 hour ∧ tail.valid at h
  obtain ⟨hsg,hh,ht⟩ := h
  obtain ⟨a,b,rfl,_⟩ := hh.codes
  obtain ⟨hr,eh,nh⟩ := pair_num hh
  unfold parseTimeZoneOffsetString parseOffset
  rw [spell]
  simp only [Pieces.text,List.cons_append,List.nil_append,guard,hsg,ite_true,
    Option.bind_eq_bind,eh]
  cases tail with
  | hours =>
    simp [Tail.render,ParsedOffset.value,nh,Pieces.amount,Tail.mins,Tail.secs,Tail.fraction,
      nsDigits,show DecimalMV.value [] = 0 from rfl]
  | minutes e m =>
    obtain ⟨x,y,rfl,_,lt,_⟩ := Pair.codes ht
    obtain ⟨mn,em,nm⟩ := pair_num ht
    simp [Tail.render,nonempty,identify e x lt,after,em,ParsedOffset.value,nh,nm,
      Pieces.amount,Tail.mins,Tail.secs,Tail.fraction,nsDigits,show DecimalMV.value [] = 0 from rfl]
  | seconds e m s f =>
    obtain ⟨hm,hs,hf⟩ := ht
    obtain ⟨x,y,rfl,_,lt,_⟩ := hm.codes
    obtain ⟨u,v,rfl,_⟩ := hs.codes
    obtain ⟨mn,em,nm⟩ := pair_num hm
    obtain ⟨sc,es,ns⟩ := pair_num hs
    obtain ⟨nano,ef,nf⟩ := fraction_num hf
    simp [Tail.render,List.append_assoc,nonempty,identify e x lt,after,em,es,ef,
      ParsedOffset.value,nh,nm,ns,nf,Pieces.amount,Tail.mins,Tail.secs,Tail.fraction]

end Ecma262.ValueDomain.DateAudit.Offset
