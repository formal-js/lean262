module

public import Ecma262.Runtime.SourceAgreement.Localization.Holes

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Holes
open Grammar Layouts Nesting Comma Residual

def args : List Argument := [.pass .Yield,.pass .Await]
def entryRows (base : NT) : List (List Atom) :=
  [[.call base args],[.call .Elision [],.call base args]]

def listRows (list entry : NT) : List (List Atom) :=
  [[.call entry args],[.call list args,.word [44],.call entry args]]

def Element (nt : NT) := free false nt = true ∧ 1 < threshold nt

private def View (base : NT) (slots : List Atom) (xs : List Node) :=
  ∃ pre body : Stream, Only pre ∧ Nonempty body ∧ Hidden 1 body ∧
    xs.flatMap Node.span = pre ++ body ∧
    slots = (if pre.isEmpty then [.call base args] else [.call .Elision [],.call base args]) ∧
    xs.map width = (if pre.isEmpty then [body.length] else [pre.length,body.length])

private theorem view {row : List Atom} (ok : Element base) (m : row ∈ entryRows base) (a : Fits c env row xs) :
    View base row xs := by
  simp only [entryRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases a with
    | call syn p next =>
      cases next
      exact ⟨[],_,rfl,nonempty syn p ok.1,(summary p syn).hidden ok.2,
        by simp [Node.span],rfl,rfl⟩
  · cases a with
    | call _ first more =>
      cases more with
      | call syn p next =>
        cases next
        obtain ⟨all,ne⟩ := elision first
        refine ⟨_,_,all,nonempty syn p ok.1,(summary p syn).hidden ok.2,?_,?_,?_⟩
        · simp [Node.span]
        · simp [ne]
        · simp [ne,width,Node.span]

theorem entry (forms : rows c nt = entryRows base) (ok : Element base) :
    Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  rw [forms] at l r
  obtain ⟨_,_,u,v,_,left,x,s⟩ := view ok l a
  obtain ⟨_,_,u',v',_,right,y,t⟩ := view ok r b
  obtain ⟨rfl,rfl⟩ := cut u u' v v' (left.symm.trans (p.span.trans (q.span.symm.trans right)))
  exact bad.elim (fun h => h.1 (x.trans y.symm)) (fun h => h.2.2 (s.trans t.symm))

theorem entryLeading (forms : rows c nt = entryRows base) (ok : Element base)
    (syn : LexicalAudit.syntactic nt = true) (p : Licensed c nt env ts rest xs) : Leading ts := by
  obtain ⟨_,l,a⟩ := layout syn p
  rw [forms] at l
  obtain ⟨_,_,u,_,v,eq,_⟩ := view ok l a
  rw [←p.span,eq]
  exact leading u v

private theorem step (a : Fits c env [.call list args,.word [44],.call item args] xs)
    (start : free true list = true) (balance : delta list = 0)
    (forms : rows c item = entryRows base) (ok : Element base) :
    ∃ left t right, Listed left ∧ mark t = true ∧ Leading right ∧
      xs.flatMap Node.span = left ++ t :: right ∧ xs.map width = [left.length,1,right.length] := by
  generalize e : [44] = commaWord at a
  cases a with
  | call s p more =>
    cases more with
    | word t tail =>
      cases tail with
      | call syn q end' =>
        cases end'
        exact ⟨_,t,_,listed s p start balance,beq_iff_eq.mpr e.symm,
          entryLeading forms ok syn q,by simp [Node.span],rfl⟩

private theorem plain (a : Fits c env [.call item args] xs)
    (forms : rows c item = entryRows base) (ok : Element base) :
    Leading (xs.flatMap Node.span) := by
  cases a with
  | call syn p next =>
    cases next
    simpa only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] using
      entryLeading forms ok syn p

theorem sequence (lists : rows c nt = listRows nt item)
    (forms : rows c item = entryRows base) (ok : Element base)
    (start : free true nt = true) (balance : delta nt = 0) : Safe c n m d nt := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  rw [lists] at l r
  simp only [listRows,List.mem_cons,List.not_mem_nil,or_false] at l r
  have eq := p.span.trans q.span.symm
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · rcases bad with ⟨ne,_⟩|⟨_,_,ne⟩
    · exact ne rfl
    · exact ne (equalWidths a b (by simp [anchored,fixed]) eq)
  · obtain ⟨_,_,_,left,t,_,marks,_⟩ := step b start balance forms ok
    have hidden := plain a forms ok
    rw [eq,marks] at hidden
    exact left.different t hidden
  · obtain ⟨_,_,_,left,t,_,marks,_⟩ := step a start balance forms ok
    have hidden := plain b forms ok
    rw [←eq,marks] at hidden
    exact left.different t hidden
  · obtain ⟨_,_,_,i,t,s,x,u⟩ := step a start balance forms ok
    obtain ⟨_,_,_,j,v,k,y,z⟩ := step b start balance forms ok
    obtain ⟨rfl,rfl,rfl⟩ := Holes.split i j t v s k (x.symm.trans (eq.trans y))
    exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 (u.trans z.symm))



def selected : NT → Bool
  | .AssignmentElisionElement | .BindingElisionElement
  | .AssignmentElementList | .BindingElementList => true
  | _ => false

theorem selectedSound (ok : selected nt = true) : Safe c n m d nt := by
  unfold selected at ok
  split at ok
  · exact entry (base := .AssignmentElement) rfl ⟨rfl,by decide⟩
  · exact entry (base := .BindingElement) rfl ⟨rfl,by decide⟩
  · exact sequence (item := .AssignmentElisionElement) (base := .AssignmentElement)
      rfl rfl ⟨rfl,by decide⟩ rfl rfl
  · exact sequence (item := .BindingElisionElement) (base := .BindingElement)
      rfl rfl ⟨rfl,by decide⟩ rfl rfl
  · contradiction

def sites (c : Config) (n m d : Nat) :=
  (Residual.filtered c n m d).filter fun nt => !selected nt

theorem select (h : Located c n m d w (Residual.filtered c n m d)) :
    Located c n m d w (sites c n m d) :=
  h.refine _ fun _ yes => selectedSound yes

end Ecma262.Runtime.SourceAgreement.Localization.Holes
