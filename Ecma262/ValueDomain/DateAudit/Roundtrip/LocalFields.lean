module

public import Ecma262.ValueDomain.DateAudit.Roundtrip.UTC
public import Ecma262.ValueDomain.DateAudit.Wall

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Roundtrip
open Grammar Grammar.StringNumeric Ecma262.Runtime Ecma262.Runtime.DateFn TimeZone

def floorSecond (w : Int) := w / 1000 * 1000

theorem local_bounded (w : Int) : Bounded (LocalDateFn.parts w) := by
  refine ⟨unbounded_date_bounds w,?_⟩
  simp only [LocalDateFn.parts,hourFromTime,minuteFromTime,secondFromTime,millisecondFromTime]
  omega

theorem local_wall (w : Int) :
    let p := LocalDateFn.parts w
    (timeFields (dateFields p) p).wall = some (floorSecond w) := by
  intro p
  obtain ⟨hd,hh,hm,hs,_⟩ := local_bounded w
  have same : (⟨p.month.val + 1 - 1,by omega⟩ : Fin 12) = p.month := Fin.ext rfl
  have v : 1 ≤ p.date.toNat ∧ p.date.toNat ≤ 31 ∧ p.minute.toNat < 60 ∧
      p.second.toNat < 60 ∧ 0 < 1000 := by unfold p;omega
  have u : p.hour.toNat < 24 := by unfold p;omega
  have m : 1 ≤ p.month.val+1 ∧ p.month.val+1 ≤ 12 := by omega
  simp only [timeFields,dateFields,DateParse.Fields.wall,guard,Bool.and_self,ite_true,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some,v,u,true_or,and_self,
    dite_eq_left m,same,Option.some.injEq]
  rw [Int.toNat_of_nonneg (show 0 ≤ p.date by unfold p;omega),Int.toNat_of_nonneg hh.1,
      Int.toNat_of_nonneg hm.1,Int.toNat_of_nonneg hs.1]
  simp only [p,LocalDateFn.parts,dateFromTime,dayWithinYear,day,hourFromTime,minuteFromTime,
    secondFromTime,floorSecond]
  omega

def delta (sys : System) (t : Date.Time) :=
  offsetMilliseconds (localOffsetNanoseconds sys (.ofInt t.val))

theorem local_parts (sys : System) (t : Date.Time) (small : (delta sys t).natAbs < 86400000) :
    LocalDateFn.localParts sys (.ofInt t.val) = LocalDateFn.parts (t.val + delta sys t) := by
  have h := t.property
  change LocalDateFn.parts ((Number.ofInt t.val).add (.ofInt (delta sys t))).intForBits = _
  rw [Date.Exact.add _ _ (by omega) (by omega),(Date.Exact.finite_int _ (by omega)).2.2]

def printed (d : Int) : Int := Number.signed (decide (d < 0)) (d.natAbs / 60000 * 60000)

theorem pair_spelling {n : Nat} (small : n < 100) :
    ∃ a b : Unit16, padded n 2 = [a,b] ∧ NumericText.readDigits decimal [a.val,b.val] = some n := by
  obtain ⟨valid,ne,value⟩ := pad_facts n 2
  have eq := read_decimal _ valid ne
  rw [value,pad] at eq
  have len := pad_length (by decide) (show n < 10^2 from small)
  generalize padded n 2 = ds at eq len ⊢
  match ds with
  | [] | [_] | _::_::_::_ => simp at len
  | [a,b] => exact ⟨_,_,rfl,eq⟩

theorem zone_text (f : DateParse.Fields) (d : Int) (small : d.natAbs < 86400000) :
    ∃ g a b c x : Unit16,
      LocalDateFn.offsetText d = [g,a,b,c,x] ∧ (g.val == 45) = decide (d < 0) ∧
      DateParse.zone f [g.val,a.val,b.val,58,c.val,x.val] =
        some {f with offset := some (printed d),validOffset := true} := by
  let hr := (hourFromTime d.natAbs).toNat
  let mi := (minuteFromTime d.natAbs).toNat
  have hh : hr < 24 := by unfold hr hourFromTime;omega
  have hm : mi < 60 := by unfold mi minuteFromTime;omega
  have equal : hr*60 + mi = d.natAbs / 60000 := by
    unfold hr mi hourFromTime minuteFromTime
    omega
  have exactAbs := (Date.Exact.finite_int d.natAbs (by omega)).2.2
  obtain ⟨a,b,ab,d1⟩ := pair_spelling (show hr < 100 by omega)
  obtain ⟨c,x,cx,d2⟩ := pair_spelling (show mi < 100 by omega)
  unfold LocalDateFn.offsetText
  rw [exactAbs]
  refine ⟨if d < 0 then 45 else 43,a,b,c,x,?_,?_,?_⟩
  · change (if d < 0 then 45 else 43) :: padded hr 2 ++ padded mi 2 = _;rw [ab,cx];rfl
  · split
    next neg => rw [decide_eq_true neg];rfl
    next pos => rw [decide_eq_false pos];rfl
  split
  next neg =>
    change DateParse.zone f [45,a.val,b.val,58,c.val,x.val] = _
    simp [DateParse.zone,guard,d1,d2,equal,printed,neg,hh,hm]
  next pos =>
    change DateParse.zone f [43,a.val,b.val,58,c.val,x.val] = _
    simp [DateParse.zone,guard,d1,d2,equal,printed,pos,hh,hm]

def localTail (p : Parts) (zone : Units) : Units :=
  monthName p.month ++ [32] ++ padded p.date.toNat 2 ++ [32] ++ yearTime p zone

theorem local_form (sys : System) (t : Date.Time) (name : Option JSString)
    (small : (delta sys t).natAbs < 86400000) :
    let p := LocalDateFn.parts (t.val + delta sys t)
    LocalDateFn.dateUnits sys (.ofInt t.val) name =
      weekdayName p.weekDay ++ [32] ++
      localTail p (LocalDateFn.offsetText (delta sys t) ++ LocalDateFn.zoneName name) := by
  simp [LocalDateFn.dateUnits,dateString,local_parts sys t small,localTail,yearTime,
    LocalDateFn.timeZoneString,delta]

theorem local_header {s : JSString} {p : Parts} {zone : Units} (bd : Bounded p)
    (spell : s.val = weekdayName p.weekDay ++ [32] ++ localTail p zone) :
    s.val[3]? = some 32 ∧ DateParse.monthNumber ((s.val.drop 4).take 3) = some (p.month.val+1) ∧
    (s.val.drop 4).drop 7 = yearTime p zone ∧
    ∃ rem, DateParse.digits 2 (((s.val.drop 4).drop 4).map Fin.val) = some (p.date.toNat,rem) := by
  have h := bd.1
  have hi : p.date.toNat < 10^2 := by omega
  have len := pad_length (by decide) hi
  rw [spell]
  constructor
  · rw [List.append_assoc,List.getElem?_append_right (by simp [week_length]),week_length]
    rfl
  rw [List.drop_left' (by simp [week_length]),localTail]
  refine ⟨?_,List.drop_left' (by simp [month_length,len]),?_⟩
  · simp only [List.append_assoc,List.take_left' (month_length p.month),month_read]
  rw [List.append_assoc _ [32] (yearTime _ _),List.append_assoc,
      List.drop_left' (by simp [month_length]),List.map_append]
  exact ⟨_,pad_read (by decide) hi _⟩

theorem displayed_local (r : Realm) {s : JSString} (t : Date.Time)
    (small : (delta r.timeZone t).natAbs < 86400000)
    (spell : s.val = LocalDateFn.dateUnits r.timeZone (.ofInt t.val)
      (r.timeZoneName (.ofInt t.val))) :
    let d := delta r.timeZone t
    DateParse.displayed r s =
      DateParse.displayedLocal r.timeZone r.timeZoneName s.val (floorSecond (t.val+d))
        (printed d) (decide (d < 0)) := by
  intro d
  let w := t.val + d
  let p := LocalDateFn.parts w
  have form := spell.trans (local_form r.timeZone t _ small)
  obtain ⟨space,mon,rest,rem,day⟩ := local_header (p := p) (local_bounded w) form
  obtain ⟨g,a,b,c,x,zone,sign,offset⟩ := zone_text (timeFields (dateFields p) p) d small
  change (s.val.drop 4).drop 7 = yearTime p (LocalDateFn.offsetText d ++ _) at rest
  rw [zone] at rest
  simp only [DateParse.displayed,space,show (some (32:Unit16) == some 44) = false from rfl,
    Bool.false_eq_true,ite_false,List.drop_zero,mon,day,rest,year_time,
    Option.bind_eq_bind,Option.bind_some]
  have clock := clock_display (p := p) (local_bounded w)
  unfold dateFields at clock
  rw [clock]
  have wall : (timeFields (dateFields p) p).wall = some (floorSecond w) := local_wall w
  unfold dateFields at wall offset
  simp only [Option.bind_some,List.cons_append,List.nil_append,List.map_cons,
    wall,offset,guard,ite_true,sign]
  rfl

end Ecma262.ValueDomain.DateAudit.Roundtrip
