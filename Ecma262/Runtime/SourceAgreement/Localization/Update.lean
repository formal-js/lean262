module

public import Ecma262.Runtime.SourceAgreement.Localization.EdgeWords

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Prefixes
open Grammar Layouts Residual

private def left := Atom.call .LeftHandSideExpression Holes.args
private def unary := Atom.call .UnaryExpression Holes.args
private def afterWord (word : List Nat) := [left,Atom.word word]
private def before (word : List Nat) := [Atom.word word,unary]
private def variants := [left] :: (changes.map afterWord ++ changes.map before)

private def classify (ts : Stream) :=
  let words := text ts
  let front := words.head?.getD []
  let back := words.reverse.head?.getD []
  if changes.contains front then before front
  else if changes.contains back then afterWord back
  else [left]

def operators (enabled : Bool) :=
  unaryWords ++ if enabled then [waiting] else []

private theorem clear (e : Bool) (w : List Nat) (h : w ∈ changes) :
    w ∉ operators e := by
  simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> cases e <;> decide

private theorem edges (h : Licensed c .LeftHandSideExpression env ts rest xs) :
    ∃ w tail v end', text ts = w :: tail ∧ (text ts).reverse = v :: end' ∧
      w ∉ changes ∧ v ∉ changes ∧ w ∉ operators (env .Await) := by
  obtain ⟨w,a,start,absent⟩ := lhs h false
  obtain ⟨v,b,last,ok⟩ := lhs h true
  refine ⟨w,a,v,b,start,last,?_,ok,?_⟩
  · exact fun k => absent (List.mem_append_left _ (List.mem_append_left _ k))
  · intro k
    apply absent
    unfold operators at k
    exact (List.mem_append.mp k).elim
      (fun l => List.mem_append_left _ (List.mem_append_right _ l))
      (List.mem_append_right _)

private theorem project (p : Fits c env slots xs) (m : slots ∈ variants) :
    slots = classify (xs.flatMap Node.span) ∧
      ∃ w tail, text (xs.flatMap Node.span) = w :: tail ∧ w ∉ operators (env .Await) := by
  rcases List.mem_cons.mp m with rfl|m
  · unfold left at p
    cases p with
    | call _ lic rest =>
      cases rest
      obtain ⟨w,t,v,u,h,k,no,absent,safe⟩ := edges lic
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      refine ⟨?_,w,t,h,safe⟩
      unfold classify
      rw [h] at k
      simp only [k,List.head?_cons,Option.getD_some,h,List.contains_iff_mem,no,absent,
        ite_false,left]
  rcases List.mem_append.mp m with end'|start
  · obtain ⟨op,mem,rfl⟩ := List.mem_map.mp end'
    unfold afterWord left at p
    cases p with
    | call _ lic more =>
      obtain ⟨word,_,rfl,eq,end'⟩ := Holes.stripWord more
      cases end'
      obtain ⟨w,t,v,u,h,k,no,_,safe⟩ := edges lic
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      have app (ts : Stream) : text (ts ++ [word]) = text ts ++ [op] := by
        simp [text,eq]
      refine ⟨?_,w,t ++ [op],by rw [app,h,List.cons_append],safe⟩
      simp [classify,app,h,no,mem,afterWord,left]
  · obtain ⟨op,mem,rfl⟩ := List.mem_map.mp start
    unfold before at p
    obtain ⟨word,_,rfl,eq,more⟩ := Holes.stripWord p
    cases more with
    | call _ lic end' =>
      cases end'
      refine ⟨?_,_,_,rfl,?_⟩
      · simp [classify,text,Node.span,eq,mem,before]
      · change word.text.map Fin.val ∉ _;rw [eq]; exact clear _ op mem



theorem updateExpression (c : Config) (n m d : Nat) : Safe c n m d .UpdateExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  have eq := p.span.trans q.span.symm
  change _ ∈ variants at l r
  have same := (project a l).1.trans ((congrArg classify eq).trans (project b r).1.symm)
  cases same
  have widths : variants.all (Enclosure.determined c 0) = true := rfl
  exact bad.elim (fun h => h.1 rfl)
    (fun h => h.2.2 (Enclosure.widths a b (List.all_eq_true.mp widths _ l) eq))

theorem updateStart (p : Licensed c .UpdateExpression env ts rest xs) :
    ∃ w tail, text ts = w :: tail ∧ w ∉ operators (env .Await) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  rw [←p.span]
  exact (project h m).2

end Ecma262.Runtime.SourceAgreement.Localization.Prefixes
