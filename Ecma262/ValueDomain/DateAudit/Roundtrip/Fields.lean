module

public import Ecma262.Runtime.DateParse
public import Ecma262.IndexProof.Scanner
public import Ecma262.TimeValues

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Grammar Grammar.StringNumeric Ecma262.Runtime Ecma262.Runtime.DateFn Date

def pad (n width : Nat) := (padded n width).map Fin.val

theorem pad_facts (n width : Nat) :
    DecimalMV.Valid (pad n width) ∧ pad n width ≠ [] ∧ DecimalMV.value (pad n width) = n := by
  have facts := Index.digit_facts n _ (NumberFormat.spells_digits n)
  let k := width - (digits decimal n).length
  have eq : pad n width = List.replicate k 48 ++ (digits decimal n).map Fin.val := by
    rw [pad,padded,List.map_append,List.map_replicate]
    rfl
  rw [eq]
  refine ⟨?_,by simp [facts.2.1],?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with l|r
    · simp at l;omega
    exact facts.1 c r
  rw [DecimalMV.append,DecimalMV.value_zeros _ (by simp),facts.2.2.1]
  simp

theorem pad_length (pos : 1 ≤ width) (small : n < 10^width) : (padded n width).length = width := by
  have h : (digits decimal n).length ≤ width :=
    Number.Rendering.digits_length_le decimal n width pos small
  simp only [padded,List.length_append,List.length_replicate]
  omega

theorem pad_read (pos : 1 ≤ width) (small : n < 10^width) (tail : List Nat) :
    DateParse.digits width (pad n width ++ tail) = some (n,tail) := by
  obtain ⟨valid,ne,num⟩ := pad_facts n width
  have len : (pad n width).length = width := by rw [pad,List.length_map,pad_length pos small]
  have take : (pad n width ++ tail).take width = pad n width :=
    by simpa only [len] using List.take_left (l₁ := pad n width) (l₂ := tail)
  have drop : (pad n width ++ tail).drop width = tail :=
    by simpa only [len] using List.drop_left (l₁ := pad n width) (l₂ := tail)
  simp [DateParse.digits,guard,take,drop,len,read_decimal _ valid ne,num]

theorem year_read {y : Int} (hi : y.natAbs < 1000000) (tail : List Nat) :
    DateParse.year ((isoYear y).map Fin.val ++ tail) = some ({year := y},tail) := by
  rw [isoYear]
  split
  next normal =>
    change DateParse.year (pad y.toNat 4 ++ tail) = _
    have positive := pad_read (by decide) (show y.toNat < 10^4 by omega) tail
    obtain ⟨valid,ne,_⟩ := pad_facts y.toNat 4
    generalize pad y.toNat 4 = ds at *
    cases ds with
    | nil => contradiction
    | cons a ds =>
      have dig := valid a (by simp)
      have notSign : ¬ (a = 43 ∨ a = 45) := by omega
      simp only [DateParse.year,List.cons_append,ite_eq_right notSign,Option.bind_eq_bind] at positive ⊢
      simp [positive];omega
  next outer =>
    have large := pad_read (by decide) (show y.natAbs < 10^6 from hi) tail
    by_cases neg : y < 0
    · rw [ite_eq_left neg]
      change DateParse.year (45 :: (pad y.natAbs 6 ++ tail)) = _
      simp [DateParse.year,large,Number.signed,show y.natAbs ≠ 0 by omega,
        show -(y.natAbs:Int) = y by omega]
    rw [ite_eq_right neg]
    change DateParse.year (43 :: (pad y.natAbs 6 ++ tail)) = _
    simp [DateParse.year,large,Number.signed,show (y.natAbs:Int) = y by omega]

def dateFields (p : Parts) : DateParse.Fields :=
  {year := p.year,month := p.month.val+1,day := p.date.toNat}

def timeFields (f : DateParse.Fields) (p : Parts) : DateParse.Fields :=
  {f with hour := p.hour.toNat,minute := p.minute.toNat,second := p.second.toNat,offset := none}

def millisFields (p : Parts) : DateParse.Fields :=
  {timeFields (dateFields p) p with ms := p.millisecond.toNat,offset := some 0}

def Bounded (p : Parts) : Prop :=
  (1 ≤ p.date ∧ p.date ≤ 31) ∧ (0 ≤ p.hour ∧ p.hour < 24) ∧
  (0 ≤ p.minute ∧ p.minute < 60) ∧ (0 ≤ p.second ∧ p.second < 60) ∧
  (0 ≤ p.millisecond ∧ p.millisecond < 1000)

theorem bounded (t : Time) : Bounded (parts t) := by
  have h := date_bounds t
  exact ⟨⟨h.1,Int.le_trans h.2 (calendar_months _ _).2.2.1⟩,clock_bounds t⟩

theorem wall_read (t : Time) :
    (millisFields (parts t)).wall = some t.val := by
  obtain ⟨hd,hh,hm,hs,hms⟩ := bounded t
  have dv := reconstruct t
  have same : (⟨(parts t).month.val + 1 - 1,by omega⟩ : Fin 12) = (parts t).month := by
    exact Fin.ext rfl
  simp only [millisFields,timeFields,dateFields,DateParse.Fields.wall]
  simp only [guard,Bool.and_self,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  dsimp only [parts] at *
  have v : 1 ≤ (dateFromTime t).toNat ∧ (dateFromTime t).toNat ≤ 31 ∧
      (minuteFromTime t).toNat < 60 ∧ (secondFromTime t).toNat < 60 ∧
      (millisecondFromTime t).toNat < 1000 := by omega
  have u : (hourFromTime t).toNat < 24 := by omega
  have w : 1 ≤ (monthFromTime t).val+1 ∧ (monthFromTime t).val+1 ≤ 12 := by omega
  simp only [v,u,true_or,and_self,ite_true,Option.bind_some,dite_eq_left w,same,Option.some.injEq]
  unfold civilDay at dv
  omega

theorem wall_second (t : Time) (whole : millisecondFromTime t = 0) :
    (timeFields (dateFields (parts t)) (parts t)).wall = some t.val := by
  have h := wall_read t
  unfold millisFields timeFields dateFields DateParse.Fields.wall at *
  simpa only [parts,whole,Int.toNat_zero] using h

theorem clipped (t : Time) : DateParse.clipped t.val = Number.ofInt t.val := by
  have := t.property
  rw [DateParse.clipped,ite_eq_left (by omega)]

theorem decode (t : Time) : timeValue (Number.ofInt t.val) = some t :=
  runtime_decode (some t)

theorem not_nan (t : Time) : (Number.ofInt t.val).isNaN = false := by
  have finite := (time_exact t).1
  generalize Number.ofInt t.val = x at *
  cases x <;> first | rfl | contradiction

end Ecma262.ValueDomain.DateAudit.Roundtrip
