module

public import Ecma262.Runtime.SourceAgreement.Localization.Array

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Holes
open Grammar Layouts Comma Residual Nesting

private def assignment : Atom := .call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await]
private def importToken : Atom := .word [105,109,112,111,114,116]
private def bodies : List (List Atom) :=
  [[assignment],[assignment,.word [44]],[assignment,.word [44],assignment],
   [assignment,.word [44],assignment,.word [44]]]

private theorem imported (c : Config) : rows c .ImportCall =
    bodies.map (fun row => importToken :: Framed [40] [41] row) := rfl

/-- A finite sequence of assignment expressions with separators and
an optional trailing comma. The argument count limit is checked by
the production membership proof at the use site. -/
inductive Series : List Atom → Prop
  | nil : Series []
  | one : Series [assignment]
  | more : Series tail → Series (assignment :: .word [44] :: tail)

private theorem series (m : slots ∈ bodies) : Series slots := by
  simp only [bodies,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact .one
  · exact .more .nil
  · exact .more .one
  · exact .more (.more .nil)

private theorem head (p : Fits c env (assignment :: tail) xs) :
    ∃ part more, Listed part ∧ Hidden 1 part ∧
      xs.flatMap Node.span = part ++ more.flatMap Node.span ∧
      xs.map width = part.length :: more.map width ∧ Fits c env tail more := by
  unfold assignment at p
  cases p with
  | call syn lic next =>
    exact ⟨_,_,listed syn lic rfl rfl,(summary lic syn).hidden (by decide),rfl,rfl,next⟩

private theorem single (p : Fits c env [assignment] xs) :
    Hidden 1 (xs.flatMap Node.span) ∧ xs.map width = [(xs.flatMap Node.span).length] := by
  obtain ⟨_,_,_,hide,eq,w,next⟩ := head p
  cases next
  simp only [List.flatMap_nil,List.append_nil,List.map_nil] at eq w
  rw [eq]
  exact ⟨hide,w⟩

private theorem next (p : Fits c env (assignment :: .word [44] :: tail) xs) :
    ∃ part t more, Marker false 1 part t (more.flatMap Node.span) ∧
      xs.flatMap Node.span = part ++ t :: more.flatMap Node.span ∧
      xs.map width = part.length :: 1 :: more.map width ∧ Fits c env tail more := by
  obtain ⟨_,_,left,hide,eq,w,tail⟩ := head p
  obtain ⟨t,_,rfl,mark,next⟩ := stripWord tail
  have level := comma (beq_iff_eq.mpr mark)
  exact ⟨_,_,_,⟨left.balance,by rw [level],by rw [level],hide⟩,eq,w,next⟩

private theorem shorter (p : Fits c env [] xs) (q : Fits c env (assignment :: tail) ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : False := by
  cases p
  obtain ⟨_,_,k,_,e,_⟩ := head q
  exact k.present (List.append_eq_nil_iff.mp (e.symm.trans eq.symm)).1

private theorem beyond (p : Fits c env [assignment] xs)
    (q : Fits c env (assignment :: .word [44] :: tail) ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : False := by
  obtain ⟨_,_,_,mark,sep,_⟩ := next q
  exact (single p).1 _ _ _ (eq.trans sep) mark.before mark.level

theorem Series.unique (sx : Series x) (sy : Series y)
    (p : Fits c env x xs) (q : Fits c env y ys)
    (eq : xs.flatMap Node.span = ys.flatMap Node.span) : x = y ∧ xs.map width = ys.map width := by
  induction sx generalizing y xs ys with
  | nil =>
    cases sy with
    | nil => cases p;cases q;exact ⟨rfl,rfl⟩
    | one | more => exact (shorter p q eq).elim
  | one =>
    cases sy with
    | nil => exact (shorter q p eq.symm).elim
    | more => exact (beyond p q eq).elim
    | one => exact ⟨rfl,by rw [(single p).2,(single q).2,eq]⟩
  | more _ ih =>
    cases sy with
    | nil => exact (shorter q p eq.symm).elim
    | one => exact (beyond q p eq.symm).elim
    | more sy =>
      obtain ⟨_,_,_,a,e,w,l⟩ := next p
      obtain ⟨_,_,_,b,g,u,r⟩ := next q
      obtain ⟨rfl,rfl,h⟩ := a.same b (e.symm.trans (eq.trans g))
      obtain ⟨rfl,v⟩ := ih sy l r h
      exact ⟨rfl,by rw [w,u,v]⟩

theorem importCall (c : Config) (n m d : Nat) : Safe c n m d .ImportCall := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  rw [imported] at l r
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp l
  obtain ⟨_,v,rfl⟩ := List.mem_map.mp r
  obtain ⟨_,_,rfl,_,a'⟩ := stripWord a
  obtain ⟨_,_,rfl,_,b'⟩ := stripWord b
  obtain ⟨_,_,_,left,sizes,l'⟩ := trim a'
  obtain ⟨_,_,_,right,widths,r'⟩ := trim b'
  have eq := (List.cons.inj (p.span.trans q.span.symm)).2
  have inside := sameInside (left.symm.trans (eq.trans right))
  obtain ⟨rfl,same⟩ := (series u).unique (series v) l' r' inside
  rw [same] at sizes
  exact bad.elim (fun h => h.1 rfl)
    (fun h => h.2.2 (congrArg (List.cons 1) (sizes.trans widths.symm)))

end Ecma262.Runtime.SourceAgreement.Localization.Holes

namespace Ecma262.Runtime.SourceAgreement.Localization.Holes
open Grammar Residual SourceCode SourceRejection

def enclosed : NT → Bool
  | .ImportCall | .ArrayLiteral => true
  | _ => false

theorem enclosedSound (yes : enclosed nt = true) : Safe c n m d nt := by
  unfold enclosed at yes
  split at yes
  · exact importCall _ _ _ _
  · exact arrayLiteral _ _ _ _
  · contradiction

def filtered (c : Config) (n m d : Nat) :=
  (Holes.sites c n m d).filter fun nt => !enclosed nt

theorem disagreement {entry : Entry} (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (Holes.filtered (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Residual.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d =>
    (select (bad n m d)).refine _ fun _ yes => enclosedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Holes
