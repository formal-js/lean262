module

public import Ecma262.ValueDomain.DateAudit.Offset.Components

@[expose] public section

namespace Ecma262.ValueDomain.DateAudit.Offset
open Grammar Grammar.StringNumeric

structure Pieces where
  sign : Nat
  hour : List Nat
  tail : Tail

def Pieces.valid (p : Pieces) :=
  (p.sign = 43 ∨ p.sign = 45) ∧ Pair 24 p.hour ∧ p.tail.valid

def Pieces.text (p : Pieces) := p.sign :: (p.hour ++ p.tail.render)

/-- Extract the sign, hour, both MinuteSecond spellings and the complete
TemporalDecimalFraction, separator included, from the matched nodes. -/
def extract (node : Node) : Option Pieces := do
  match node.children with
  | [sign,hour] =>
    return ⟨← sign.text.head?,hour.text,.hours⟩
  | [sign,hour,sub] =>
    return ⟨← sign.text.head?,hour.text,← tailFrom (extended sub) sub.children⟩
  | _ => none

def body (atoms : List Atom) := [.call .ASCIISign [],.call .Hour []] ++ atoms

theorem main_sound (ok : Observed (body rest) ns) :
    ∃ sign hour tail c, ns = sign::hour::tail ∧ Observed rest tail ∧
      sign.text = [c] ∧ (c = 43 ∨ c = 45) ∧ Pair 24 hour.text := by
  obtain ⟨a,more,rfl,ha,t⟩ := ok.call no_args
  obtain ⟨b,tail,rfl,hb,rest⟩ := t.call no_args
  obtain ⟨c,eq,hc⟩ := single_sound (codes := [43,45]) ha rfl
  exact ⟨a,b,tail,c,rfl,rest,eq,by simpa using hc,hour_sound hb⟩

theorem withSub (e : Bool)
    (ok : Observed (body [.call .HourSubcomponents (param e)]) ns) :
    ∃ p, extract (treeOf .UTCOffset ns) = some p ∧ p.valid ∧
      ns.flatMap Node.text = p.text := by
  obtain ⟨sign,hour,tail,c,rfl,h,eq,hc,hh⟩ := main_sound ok
  obtain ⟨sub,t,rfl,he,ht,v,tx⟩ := sub_sound e h
  simp only [Node.children] at ht
  exact ⟨⟨c,hour.text,t⟩,by simp [extract,treeOf,Node.children,eq,he,ht],
    ⟨hc,hh,v⟩,by simp [Pieces.text,eq,tx]⟩

theorem root_sound (ok : Child .UTCOffset node) :
    ∃ p, extract node = some p ∧ p.valid ∧ node.text = p.text := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change r ∈ rulesUTCOffset at m
  simp only [rulesUTCOffset,List.mem_cons,List.not_mem_nil,or_false] at m
  rw [tree_text]
  rcases m with rfl|rfl|rfl
  · obtain ⟨sign,hour,tail,c,rfl,t,eq,hc,hh⟩ := main_sound (rest := []) h
    rw [t.done]
    exact ⟨⟨c,hour.text,.hours⟩,by simp [extract,treeOf,Node.children,eq],
      ⟨hc,hh,trivial⟩,by simp [Pieces.text,eq,Tail.render]⟩
  · exact withSub true h
  exact withSub false h

theorem utcBody (e : Bool) :
    Rule.mk [] (body [.call .HourSubcomponents (param e)]) .always ∈ productions {} .UTCOffset := by
  change _ ∈ rulesUTCOffset
  cases e
  · exact .tail _ (.tail _ (.head _))
  exact .tail _ (.head _)

theorem root_reads {p : Pieces} (ok : p.valid) : Reads .UTCOffset p.text := by
  obtain ⟨c,h,t⟩ := p
  obtain ⟨hc,hh,ht⟩ := ok
  have sign : Reads .ASCIISign [c] :=
    single_reads (codes := [43,45]) rfl (by simpa using hc) (by dsimp at hc;omega)
  have hour := hour_reads hh
  cases t with
  | hours =>
    exact Reads.always (by change _ ∈ rulesUTCOffset;exact .head _)
      (sign.cons no_args (hour.cons no_args Accepts.done))
  | minutes e m =>
    exact Reads.always (utcBody e)
      (sign.cons no_args (hour.cons no_args (minutes_reads e ht)))
  | seconds e m s f =>
    obtain ⟨hm,hs,hf⟩ := ht
    exact Reads.always (utcBody e)
      (sign.cons no_args (hour.cons no_args (seconds_reads e hm hs hf)))

theorem pair_allowed (h : Pair n xs) : Allowed xs :=
  fun x hx => .inl (Nat.lt_of_le_of_lt (h.1 x hx).2 (by decide))

theorem fraction_allowed (h : xs = [] ∨ Fraction xs) : Allowed xs := by
  rcases h with rfl|⟨s,ds,rfl,hs,_,_,valid⟩
  · simp [Allowed]
  intro x hx
  rcases List.mem_cons.mp hx with rfl|inDs
  · left;omega
  exact .inl (Nat.lt_of_le_of_lt (valid x inDs).2 (by decide))

theorem sep_allowed (e : Bool) : Allowed (sep e) := by
  cases e <;> simp [Allowed,sep]

theorem combine (a : Allowed xs) (b : Allowed ys) : Allowed (xs ++ ys) :=
  fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

theorem tail_allowed {t : Tail} (ok : t.valid) : Allowed t.render := by
  cases t with
  | hours => simp [Tail.render,Allowed]
  | minutes e m => exact combine (sep_allowed e) (pair_allowed ok)
  | seconds e m s f =>
    obtain ⟨hm,hs,hf⟩ := ok
    exact combine (combine (combine (combine (sep_allowed e) (pair_allowed hm)) (sep_allowed e))
      (pair_allowed hs)) (fraction_allowed hf)

theorem allowed {p : Pieces} (ok : p.valid) : Allowed p.text := by
  have sign : Allowed [p.sign] := by have := ok.1;simp [Allowed];omega
  exact combine sign (combine (pair_allowed ok.2.1) (tail_allowed ok.2.2))

theorem parsed (d : RuntimeParse .UTCOffset s) :
    ∃ p, extract (root d) = some p ∧ p.valid ∧ s.val.map Fin.val = p.text := by
  obtain ⟨ok,spelling⟩ := root_observed d
  obtain ⟨p,eq,h,tx⟩ := root_sound ok
  have same := spelling.symm.trans tx
  exact ⟨p,eq,h,(code_units s (by rw [same];exact allowed h)).trans same⟩

theorem accepts {p : Pieces} (ok : p.valid) (eq : s.val.map Fin.val = p.text) :
    Nonempty (RuntimeParse .UTCOffset s) :=
  Reads.parse (eq.symm ▸ root_reads ok) (eq.symm ▸ allowed ok)

end Ecma262.ValueDomain.DateAudit.Offset
