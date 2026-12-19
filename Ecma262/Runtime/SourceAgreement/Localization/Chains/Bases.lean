module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Frame

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Nesting Enclosure

theorem superProperty (p : Licensed c .SuperProperty env ts rest xs) :
    ∃ f, Closed ts f 0 ∧ f.atomic = true ∧ f.subject = .super := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ ([Form.index,.name].map (fun f => Atom.word superWord :: segment false f)) at m
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,_,rfl,k,next⟩ := Holes.stripWord h
  obtain ⟨s,plain,form,u,_⟩ := decode next (p.children rfl).tail
  have zero : weight s = 0 := by
    rw [weight,form]
    rcases List.mem_cons.mp mem with rfl|m
    · rfl
    · cases List.mem_singleton.mp m;rfl
  have ok := special (superSeed k) (by decide) u plain
  rw [zero] at ok
  rw [←p.span]
  exact ⟨_,ok,rfl,rfl⟩

private def named : Step := ⟨.name,false,2⟩

private theorem metaEnd (p : Fits c env [.word w,.word dot,.word labelWord] xs)
    (balance : (physical labelWord).1 = 0) (role : fromKind (Categories.kind labelWord) = .name)
    (no : labelWord ≠ optional) (brace : labelWord ≠ [123]) :
    ∃ t tail, xs.flatMap Node.span = t :: tail ∧ spellingOf t = w ∧ Trailer tail named := by
  obtain ⟨t,_,rfl,start,a⟩ := Holes.stripWord p
  obtain ⟨d,_,rfl,k,b⟩ := Holes.stripWord a
  obtain ⟨u,_,rfl,e,h⟩ := Holes.stripWord b
  cases h
  exact ⟨t,[d,u],rfl,start,rfl,[d],[u],rfl,⟨d,rfl,k⟩,Payload.word e balance role no brace⟩

private theorem target (p : Licensed c .NewTarget env ts rest xs) :
    Closed ts ((atom .target named).bump) 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word newWord,.word dot,.word [116,97,114,103,101,116]]] at m
  cases List.mem_singleton.mp m
  obtain ⟨t,tail,e,k,trailer⟩ := metaEnd h rfl rfl (by decide) (by decide)
  rw [←p.span,e]
  exact ⟨(emptySeed.trace.add trailer (.inr rfl)).bump k,.inr (List.cons_ne_nil _ _),rfl,rfl⟩

private theorem importHead (p : Licensed c .ImportMeta env ts rest xs) :
    Closed ts (atom .importCall named) 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word importWord,.word dot,.word [109,101,116,97]]] at m
  cases List.mem_singleton.mp m
  obtain ⟨t,tail,e,k,trailer⟩ := metaEnd h rfl rfl (by decide) (by decide)
  rw [←p.span,e]
  exact special (importSeed k) (by decide) trailer rfl

theorem metaProperty (p : Licensed c .MetaProperty env ts rest xs) :
    ∃ f, Closed ts f 0 ∧ f.atomic = true ∧ f.subject ≠ .super := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.call .NewTarget []],[.call .ImportMeta []]] at m
  rw [←p.span]
  rcases List.mem_cons.mp m with rfl|m
  · cases h with
    | call _ lic tail =>
      cases tail
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      exact ⟨_,target lic,rfl,by decide⟩
  · cases List.mem_singleton.mp m
    cases h with
    | call _ lic tail =>
      cases tail
      simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil]
      exact ⟨_,importHead lic,rfl,by decide⟩


theorem superInvocation (p : Licensed c .SuperCall env ts rest xs) :
    ∃ f, Closed ts f (-1) ∧ f.atomic = true ∧ f.subject = .super := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[Atom.word superWord,.call .Arguments Holes.args]] at m
  cases List.mem_singleton.mp m
  obtain ⟨t,_,rfl,e,more⟩ := Holes.stripWord h
  cases more with
  | @call _ _ args _ _ _ _ _ lic end' =>
    cases end'
    have trailer : Trailer args ⟨.arguments,false,args.length⟩ :=
      ⟨rfl,[],_,rfl,rfl,Payload.arguments lic⟩
    rw [←p.span]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Node.span]
    exact ⟨_,special (superSeed e) (by decide) trailer rfl,rfl,rfl⟩

private def expr := Atom.call .AssignmentExpression [.on .In,.pass .Yield,.pass .Await]
private def args : List (List Atom) := [
  [.word [40],expr,.word [41]],
  [.word [40],expr,.word [44],.word [41]],
  [.word [40],expr,.word [44],expr,.word [41]],
  [.word [40],expr,.word [44],expr,.word [44],.word [41]]]

theorem importInvocation (p : Licensed c .ImportCall env ts rest xs) :
    ∃ f, Closed ts f (-1) ∧ f.atomic = true ∧ f.subject ≠ .super := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ args.map (Atom.word importWord :: ·) at m
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,ys,rfl,e,more⟩ := Holes.stripWord h
  have whole := whole more
    (List.all_eq_true.mp (show args.all (isolated c 0) = true from rfl) _ mem)
  have zero : depth ts = 0 := (summary p rfl).balance
  have eq : ts = t :: ys.flatMap Node.span := p.span.symm
  rw [eq,cons,stamp,e] at zero
  change 0 + depth (ys.flatMap Node.span) = 0 at zero
  rw [Int.zero_add] at zero
  have payload : Payload (ys.flatMap Node.span) .arguments := by
    refine ⟨⟨whole,zero⟩,?_⟩
    have first : args.all (fun a => a.head? == some (.word [40])) = true := rfl
    obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp first _ mem))
    obtain ⟨a,_,rfl,k,_⟩ := Holes.stripWord more
    intro u tail yes
    cases yes
    change spellingOf a = [40] at k
    rw [k];decide
  have trailer : Trailer (ys.flatMap Node.span) ⟨.arguments,false,(ys.flatMap Node.span).length⟩ :=
    ⟨rfl,[],_,rfl,rfl,payload⟩
  rw [eq]
  exact ⟨_,special (importSeed e) (by decide) trailer rfl,rfl,show Head.importCall ≠ .super from by decide⟩

end Ecma262.Runtime.SourceAgreement.Localization.Chains
