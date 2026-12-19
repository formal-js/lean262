module

public import Ecma262.Runtime.SourceAgreement.Localization.Segment

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar Layouts Nesting Comma Residual

structure RestRule (c : Config) (nt : NT) : Prop where
  starts : ∀ {env ts rest xs}, Licensed c nt env ts rest xs → withDots ts = true
  available : free false nt = true
  rank : 1 < threshold nt

theorem directRest (syn : LexicalAudit.syntactic nt)
    (first : (rows c nt).all (fun row => (front row).head? == some dots) = true)
    (available : free false nt = true) (rank : 1 < threshold nt) : RestRule c nt := by
  refine ⟨?_,available,rank⟩
  intro env ts rest xs p
  obtain ⟨_,m,h⟩ := layout syn p
  have yes := beq_iff_eq.mp (List.all_eq_true.mp first _ m)
  rw [←p.span]
  cases h with
  | word t next => exact beq_iff_eq.mpr (Option.some.inj yes)
  | done | call | token => contradiction

def tailRows (holes : Bool) (rest : NT) : List (List Atom) :=
  let rows := [[],[Atom.call rest Holes.args]]
  if holes then rows ++ rows.map (.call .Elision [] :: ·) else rows

private def last (rest : NT) (item : Stream) : List Atom × List Nat :=
  if item.isEmpty then ([],[]) else ([.call rest Holes.args],[item.length])

private def tail (rest : NT) (gap item : Stream) : List Atom × List Nat :=
  let r := last rest item
  if gap.isEmpty then r else (.call .Elision [] :: r.1,gap.length :: r.2)

private def full (list rest : NT) (pre gap item : Stream) : List Atom × List Nat :=
  let r := tail rest gap item
  if pre.isEmpty then r else
    (.call list Holes.args :: .word [44] :: r.1,pre.length :: 1 :: r.2)

private def Ending (item : Stream) :=
  (item = [] ∨ Holes.Nonempty item) ∧ Hidden 1 item ∧ (item = [] ∨ withDots item = true)

private theorem suffix (ok : RestRule c rest) (m : slots ∈ tailRows false rest)
    (h : Fits c env slots xs) :
    Ending (xs.flatMap Node.span) ∧ (slots,xs.map width) = last rest (xs.flatMap Node.span) := by
  simp only [tailRows,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h
    exact ⟨⟨.inl rfl,by intro pre t post e; simp at e,.inl rfl⟩,rfl⟩
  · cases h with
    | call syn p more =>
      cases more
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      have ne := Holes.nonempty syn p ok.available
      exact ⟨⟨.inr ne,(summary p syn).hidden ok.rank,.inr (ok.starts p)⟩,
        by simp [last,width,Node.span,ne.1]⟩

private theorem trailing (ok : RestRule c rest) (m : slots ∈ tailRows holes rest)
    (h : Fits c env slots xs) :
    ∃ gap item, Holes.Only gap ∧ Ending item ∧ xs.flatMap Node.span = gap ++ item ∧
      (slots,xs.map width) = tail rest gap item := by
  have k : slots ∈ tailRows false rest ∨
      ∃ row ∈ tailRows false rest, slots = .call .Elision [] :: row := by
    cases holes with
    | false => exact .inl m
    | true =>
      rcases List.mem_append.mp m with a|b
      · exact .inl a
      · obtain ⟨_,q,rfl⟩ := List.mem_map.mp b
        exact .inr ⟨_,q,rfl⟩
  rcases k with base|⟨_,base,rfl⟩
  · obtain ⟨a,b⟩ := suffix ok base h
    exact ⟨[],_,rfl,a,rfl,b⟩
  · cases h with
    | call _ left more =>
      obtain ⟨all,ne⟩ := Holes.elision left
      obtain ⟨a,b⟩ := suffix ok base more
      exact ⟨_,_,all,a,rfl,by simp [tail,ne,←b,width,Node.span]⟩

def interior (holes : Bool) (list rest : NT) :=
  tailRows holes rest ++ [[.call list Holes.args]] ++
    (tailRows holes rest).map (fun row => .call list Holes.args :: .word [44] :: row)

private def Form (list rest : NT) (slots : List Atom) (xs : List Node) :=
  (Regular (xs.flatMap Node.span) ∧ slots = [.call list Holes.args] ∧
   xs.map width = [(xs.flatMap Node.span).length]) ∨
  ∃ pre gap item, Segment (xs.flatMap Node.span) pre gap item ∧
    (item = [] ∨ withDots item = true) ∧ (slots,xs.map width) = full list rest pre gap item

private theorem decode (rule : ListRule c list) (ok : RestRule c rest)
    (mem : slots ∈ interior holes list rest) (h : Fits c env slots xs) :
    Form list rest slots xs := by
  rcases List.mem_append.mp mem with a|b
  · rcases List.mem_append.mp a with left|one
    · obtain ⟨_,_,only,⟨ne,inside,dots⟩,eq,k⟩ := trailing ok left h
      exact .inr ⟨[],_,_,⟨only,ne,inside,.inl ⟨rfl,eq⟩⟩,dots,k⟩
    · cases List.mem_singleton.mp one
      cases h with
      | call syn p more =>
        cases more
        exact .inl ⟨by simpa [Node.span] using regular rule syn p,rfl,by simp [Node.span,width]⟩
  · obtain ⟨_,m,rfl⟩ := List.mem_map.mp b
    cases h with
    | call syn left more =>
      obtain ⟨t,_,rfl,e,q⟩ := Holes.stripWord more
      obtain ⟨_,_,only,⟨ne,inside,dots⟩,eq,k⟩ := trailing ok m q
      have listed := Holes.listed syn left rule.complete rule.balanced
      exact .inr ⟨_,_,_,⟨only,ne,inside,.inr ⟨listed,t,beq_iff_eq.mpr e,
        by simp only [List.flatMap_cons,Node.span,List.singleton_append,eq]⟩⟩,
        dots,by simp [full,listed.present,←k,width,Node.span]⟩

private theorem Form.unique (a : Form list rest x xs) (b : Form list rest y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) :
    x = y ∧ xs.map width = ys.map width := by
  rcases a with ⟨p,rfl,l⟩|⟨_,_,_,s,u,h⟩ <;>
    rcases b with ⟨q,rfl,r⟩|⟨_,_,_,t,v,k⟩
  · exact ⟨rfl,by rw [l,r,eq]⟩
  · rw [eq] at p
    exact (p.excludes t v).elim
  · rw [eq] at s
    exact (q.excludes s u).elim
  · rw [eq] at s
    obtain ⟨rfl,rfl,rfl⟩ := s.unique t
    exact Prod.mk.inj (h.trans k.symm)

theorem delimited (lists : ListRule c list) (ok : RestRule c rest)
    (forms : rows c nt = (interior holes list rest).map (Holes.Framed l r)) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,a,_,b,x,y,bad⟩ := bad
  rw [forms] at a b
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp a
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp b
  obtain ⟨_,_,_,left,sizes,h⟩ := Holes.trim x
  obtain ⟨_,_,_,right,widths,k⟩ := Holes.trim y
  have eq := Holes.sameInside (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  obtain ⟨rfl,same⟩ := (decode lists ok u h).unique (decode lists ok v k) eq
  rw [same] at sizes
  exact bad.elim (fun b => b.1 rfl) (fun b => b.2.2 (sizes.trans widths.symm))

theorem bare (lists : ListRule c list) (ok : RestRule c rest)
    (forms : rows c nt = interior holes list rest) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,a,_,b,x,y,bad⟩ := bad
  rw [forms] at a b
  obtain ⟨same,widths⟩ := (decode lists ok a x).unique (decode lists ok b y)
    (p.span.trans q.span.symm)
  exact bad.elim (fun h => h.1 same) (fun h => h.2.2 widths)

end Ecma262.Runtime.SourceAgreement.Localization.Spread
