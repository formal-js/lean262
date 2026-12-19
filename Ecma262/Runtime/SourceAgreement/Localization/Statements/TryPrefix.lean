module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Lists

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements
open Grammar Layouts Nesting
namespace TryPrefix

private def args := [Argument.pass .Yield,.pass .Await,.pass .Return]
private def block := Atom.call .Block args
private def catchWord := [99,97,116,99,104]
private def finalWord := [102,105,110,97,108,108,121]

private def Group (ts : Stream) := Enclosure.Whole ts ∧ depth ts = 0

private theorem Group.unique (p : Group ts) (q : Group us)
    (eq : ts ++ rest = us ++ suffix) : ts = us := p.1.unique q.1 p.2 q.2 eq

private theorem braced (p : Licensed c .Block env ts rest xs) :
    Group ts ∧ ∃ t tail, ts = t :: tail ∧ t.text.map Fin.val = [123] := by
  refine ⟨⟨Enclosure.intact p rfl (n := 0) rfl,(summary p rfl).balance⟩,?_⟩
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word [123],.word [125]],
    [.word [123],.call .StatementList args,.word [125]]] at m
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> obtain ⟨t,_,rfl,e,_⟩ := Holes.stripWord h <;> exact ⟨t,_,rfl,e⟩

/-- After catch a parenthesized binding is followed by a block. Without
a binding the opening brace starts the only group. -/
private def Handler (ts : Stream) :=
  ∃ t first more, ts = t :: (first ++ more) ∧ t.text.map Fin.val = catchWord ∧
    Group first ∧ ∃ start tail, first = start :: tail ∧
      (if start.text.map Fin.val = [40] then Group more else more = [])

private theorem handler (p : Licensed c .Catch env ts rest xs) : Handler ts := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word catchWord,.word [40],.call .CatchParameter Holes.args,.word [41],block],
    [.word catchWord,block]] at m
  rw [←p.span]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨a,_,rfl,word,h⟩ := Holes.stripWord h
    obtain ⟨b,_,rfl,left,h⟩ := Holes.stripWord h
    cases h with
    | @call _ _ param _ _ _ _ syn lic tail =>
      obtain ⟨t,_,rfl,right,h⟩ := Holes.stripWord tail
      unfold block at h
      cases h with
      | @call _ _ body _ _ _ _ _ inner end' =>
        cases end'
        have group : Group (b :: (param ++ [t])) := by
          have f := Fits.word b (Fits.call syn lic (Fits.word t .done))
          have whole := Enclosure.whole f (n := 0) (by rw [left,right];rfl)
          have zero : depth param = 0 := (summary lic syn).balance
          refine ⟨by simpa [Node.span] using whole,?_⟩
          rw [cons,add,zero,cons,stamp,stamp,left,right]
          rfl
        exact ⟨a,_,body,by simp [Node.span],word,group,b,_,rfl,
          by rw [ite_eq_left left];exact (braced inner).1⟩
  · obtain ⟨t,_,rfl,word,h⟩ := Holes.stripWord h
    unfold block at h
    cases h with
    | call _ lic end' =>
      cases end'
      obtain ⟨g,u,tail,eq,e⟩ := braced lic
      exact ⟨t,_,[],rfl,word,g,u,tail,eq,by simp [e]⟩

private theorem Handler.unique (p : Handler ts) (q : Handler us)
    (eq : ts ++ rest = us ++ suffix) : ts = us := by
  obtain ⟨a,x,y,rfl,_,g,t,k,rfl,i⟩ := p
  obtain ⟨b,u,v,rfl,_,h,s,l,rfl,j⟩ := q
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  change ((t :: k) ++ y) ++ rest = ((s :: l) ++ v) ++ suffix at e
  rw [List.append_assoc,List.append_assoc] at e
  obtain ⟨rfl,rfl⟩ := List.cons.inj (g.unique h e)
  have same := List.append_cancel_left e
  have : y = v := by
    by_cases parens : t.text.map Fin.val = [40]
    · rw [ite_eq_left parens] at i j
      exact i.unique j same
    · rw [ite_eq_right parens] at i j
      exact i.trans j.symm
  rw [this]

private def Final (ts : Stream) :=
  ∃ t body, ts = t :: body ∧ t.text.map Fin.val = finalWord ∧ Group body

private theorem finalClause (p : Licensed c .Finally env ts rest xs) : Final ts := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word finalWord,block]] at m
  rw [←p.span]
  cases List.mem_singleton.mp m
  obtain ⟨t,_,rfl,word,h⟩ := Holes.stripWord h
  unfold block at h
  cases h with
  | call _ lic more =>
    cases more
    exact ⟨t,_,by simp [Node.span],word,(braced lic).1⟩

private theorem Final.unique (p : Final ts) (q : Final us)
    (eq : ts ++ rest = us ++ suffix) : ts = us := by
  obtain ⟨t,_,rfl,_,g⟩ := p
  obtain ⟨u,_,rfl,_,h⟩ := q
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  rw [g.unique h e]

/-- With a common enclosing suffix length, a parser cannot leave a
finally clause for the next statement. A nonterminal list boundary
excludes that keyword, while a terminal boundary is too short. -/
private theorem noShorter (p : Final ts) (b : Boundary n rest) (d : Boundary n suffix)
    (eq : rest = ts ++ suffix) : False := by
  obtain ⟨t,body,rfl,word,_⟩ := p
  rcases b with len|⟨_,no⟩
  · have ge : n ≤ suffix.length := by rcases d with e|⟨h,_⟩ <;> omega
    rw [eq,List.length_append,List.length_cons] at len
    omega
  · exact no t (body ++ suffix) eq word

private theorem distinct (p : Handler ts) (q : Final us)
    (eq : ts ++ rest = us ++ suffix) : False := by
  obtain ⟨_,_,_,rfl,a,_⟩ := p
  obtain ⟨_,_,rfl,b,_⟩ := q
  obtain rfl := (List.cons.inj eq).1
  rw [a] at b
  contradiction

private inductive Tail : Stream → Prop
  | handlerOnly (h : Handler ts) : Tail ts
  | finalOnly (f : Final ts) : Tail ts
  | both (h : Handler ts) (f : Final us) : Tail (ts ++ us)

private theorem notBoth (p : Handler ts) (q : Handler us) (f : Final extra)
    (eq : ts ++ rest = (us ++ extra) ++ suffix)
    (b : Boundary n rest) (d : Boundary n suffix) : False := by
  rw [List.append_assoc] at eq
  obtain rfl := p.unique q eq
  exact noShorter f b d (List.append_cancel_left eq)

private theorem Tail.unique (p : Tail ts) (q : Tail us)
    (eq : ts ++ rest = us ++ suffix) (b : Boundary n rest) (d : Boundary n suffix) :
    ts = us := by
  cases p with
  | handlerOnly h =>
    cases q with
    | handlerOnly k => exact h.unique k eq
    | finalOnly f => exact (distinct h f eq).elim
    | both k f => exact (notBoth h k f eq b d).elim
  | finalOnly f =>
    cases q with
    | handlerOnly h => exact (distinct h f eq.symm).elim
    | finalOnly g => exact f.unique g eq
    | both h _ =>
      rw [List.append_assoc] at eq
      exact (distinct h f eq.symm).elim
  | both h f =>
    cases q with
    | handlerOnly k => exact (notBoth k h f eq.symm d b).elim
    | finalOnly g =>
      rw [List.append_assoc] at eq
      exact (distinct h g eq).elim
    | both k g =>
      rw [List.append_assoc,List.append_assoc] at eq
      obtain rfl := h.unique k eq
      rw [f.unique g (List.append_cancel_left eq)]

private def catchAtom := Atom.call .Catch args
private def finalAtom := Atom.call .Finally args
private def tails := [[catchAtom],[finalAtom],[catchAtom,finalAtom]]

private theorem tail (p : Fits c env row xs) (mem : row ∈ tails) :
    Tail (xs.flatMap Node.span) := by
  simp only [tails,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · unfold catchAtom at p
    cases p with
    | call _ h next =>
      cases next
      simpa [Node.span] using Tail.handlerOnly (handler h)
  · unfold finalAtom at p
    cases p with
    | call _ f next =>
      cases next
      simpa [Node.span] using Tail.finalOnly (finalClause f)
  · unfold catchAtom finalAtom at p
    cases p with
    | call _ h next =>
      cases next with
      | call _ f more =>
        cases more
        simpa [Node.span] using Tail.both (handler h) (finalClause f)

private theorem decompose (p : Licensed c .TryStatement env ts rest xs) :
    ∃ t body more, ts = t :: (body ++ more) ∧ Group body ∧ Tail more := by
  obtain ⟨_,mem,f⟩ := layout rfl p
  change _ ∈ tails.map (fun row => Atom.word [116,114,121] :: block :: row) at mem
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨t,_,rfl,_,h⟩ := Holes.stripWord f
  unfold block at h
  cases h with
  | @call _ _ body _ _ _ _ _ lic more =>
    rw [←p.span]
    exact ⟨t,body,_,rfl,(braced lic).1,tail more m⟩

end TryPrefix

open TryPrefix in
theorem tryPrefix : PrefixUnique .TryStatement := by
  intro _ _ _ _ _ _ _ _ _ _ p q eq b d
  obtain ⟨t,a,x,rfl,i,u⟩ := decompose p
  obtain ⟨s,z,y,rfl,j,v⟩ := decompose q
  rw [List.cons_append,List.cons_append,List.append_assoc,List.append_assoc] at eq
  obtain ⟨rfl,e⟩ := List.cons.inj eq
  obtain rfl := i.unique j e
  rw [u.unique v (List.append_cancel_left e) b d]

end Ecma262.Runtime.SourceAgreement.Localization.Statements
