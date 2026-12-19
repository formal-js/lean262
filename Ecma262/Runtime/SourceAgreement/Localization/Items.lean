module

public import Ecma262.Runtime.SourceAgreement.Localization.Leaf

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Spread
open Grammar Layouts Nesting Comma Residual

def heads (direct : Bool) : List (List Atom) :=
  [layoutFor direct false,layoutFor direct true]

def items (direct : Bool) :=
  if direct then heads true else
    (heads false).flatMap fun row => [row,.call .Elision [] :: row]

def allRows (direct : Bool) (nt : NT) :=
  items direct ++ (items direct).map fun row => .call nt Holes.args :: .word [44] :: row

theorem arguments (c : Config) : rows c .ArgumentList = allRows true .ArgumentList := rfl

theorem elements (c : Config) : rows c .ElementList = allRows false .ElementList := by
  rfl

private def optional (n : Nat) (row : List Atom) :=
  if n = 0 then row else .call .Elision [] :: row

private def widths (n : Nat) (lengths : List Nat) :=
  if n = 0 then lengths else n :: lengths

private def Entry (direct : Bool) (slots : List Atom) (xs : List Node) :=
  ∃ pre body, Holes.Only pre ∧ Holes.Nonempty body ∧ Hidden 1 body ∧
    xs.flatMap Node.span = pre ++ body ∧
    slots = optional pre.length (layoutFor direct (withDots body)) ∧
    xs.map width = widths pre.length (lengthsFor direct (withDots body) body.length)

private theorem head (p : Fits c env slots xs) (m : slots ∈ heads direct) :
    Leaf direct slots xs := by
  rcases List.mem_cons.mp m with rfl|k
  · exact leaf (flag := false) p rfl
  · exact leaf (flag := true) p (List.mem_singleton.mp k)

private theorem entry (p : Fits c env slots xs) (m : slots ∈ items direct) :
    Entry direct slots xs := by
  have form : slots ∈ heads direct ∨
      (∃ body ∈ heads direct, slots = .call .Elision [] :: body) := by
    cases direct
    · obtain ⟨_,h,member⟩ := List.mem_flatMap.mp m
      rcases List.mem_cons.mp member with rfl|v
      · exact .inl h
      · exact .inr ⟨_,h,List.mem_singleton.mp v⟩
    · exact .inl m
  rcases form with k|⟨_,k,rfl⟩
  · have view := head p k
    exact ⟨[],_,rfl,view.noComma,view.inside,rfl,view.shape,view.lengths⟩
  · cases p with
    | call _ pre more =>
      obtain ⟨only,ne⟩ := Holes.elision pre
      have view := head more k
      refine ⟨_,_,only,view.noComma,view.inside,rfl,?_,?_⟩
      · simp only [optional, List.length_eq_zero_iff,ne,ite_false,view.shape]
      · simp only [widths, List.length_eq_zero_iff,ne,ite_false,List.map_cons,view.lengths]
        rfl

private theorem Entry.leading (e : Entry direct slots xs) : Holes.Leading (xs.flatMap Node.span) := by
  obtain ⟨_,_,a,_,hidden,eq,_⟩ := e
  rw [eq]
  exact Holes.leading a hidden

private theorem Entry.unique (p : Entry direct x xs) (q : Entry direct y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y ∧ xs.map width = ys.map width := by
  obtain ⟨_,_,a,b,_,e,f,g⟩ := p
  obtain ⟨_,_,u,v,_,l,r,s⟩ := q
  obtain ⟨rfl,rfl⟩ := Holes.cut a u b v (e.symm.trans (eq.trans l))
  exact ⟨f.trans r.symm,g.trans s.symm⟩

private theorem step (p : Fits c env (.call nt Holes.args :: .word [44] :: rest) xs)
    (free : Comma.free true nt = true) (zero : delta nt = 0)
    (m : rest ∈ items direct) :
    ∃ pre t tail, Holes.Listed pre ∧ mark t = true ∧ Entry direct rest tail ∧
      xs.flatMap Node.span = pre ++ t :: tail.flatMap Node.span ∧
      xs.map width = pre.length :: 1 :: tail.map width := by
  cases p with
  | call syn first more =>
    obtain ⟨_,_,rfl,eq,h⟩ := Holes.stripWord more
    exact ⟨_,_,_,Holes.listed syn first free zero,beq_iff_eq.mpr eq,entry h m,rfl,rfl⟩


private theorem list (forms : rows c nt = allRows direct nt)
    (free : Comma.free true nt = true) (zero : delta nt = 0) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  rw [forms] at l r
  have eq := p.span.trans q.span.symm
  rcases List.mem_append.mp l with u|u <;> rcases List.mem_append.mp r with v|v
  · obtain ⟨same,widths⟩ := (entry a u).unique (entry b v) eq
    exact bad.elim (fun h => h.1 same) (fun h => h.2.2 widths)
  · obtain ⟨_,k,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,_,_,left,t,_,e,_⟩ := step b free zero k
    have hidden := (entry a u).leading
    rw [eq,e] at hidden
    exact left.different t hidden
  · obtain ⟨_,k,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,_,left,t,_,e,_⟩ := step a free zero k
    have hidden := (entry b v).leading
    rw [←eq,e] at hidden
    exact left.different t hidden
  · obtain ⟨_,j,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,k,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,_,_,first,t,x,l,u⟩ := step a free zero j
    obtain ⟨_,_,_,second,v,y,r,z⟩ := step b free zero k
    obtain ⟨rfl,rfl,same⟩ := Holes.split first second t v x.leading y.leading
      (l.symm.trans (eq.trans r))
    obtain ⟨rfl,widths⟩ := x.unique y same
    rw [widths] at u
    exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (u.trans z.symm))

theorem argumentList (c : Config) (n m d : Nat) : Safe c n m d .ArgumentList :=
  list (arguments c) rfl rfl

theorem elementList (c : Config) (n m d : Nat) : Safe c n m d .ElementList :=
  list (elements c) rfl rfl

end Ecma262.Runtime.SourceAgreement.Localization.Spread
