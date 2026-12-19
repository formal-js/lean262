module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Member

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Residual

private def cover := command .CoverCallExpressionAndAsyncArrowHead
private def importCall := command .ImportCall
private def rowsCall := [[cover],[superCall],[importCall]] ++
  variants.map (fun f => callCall :: segment false f)

private def callShape (f : Frame) (n : Nat) : List Atom × List Nat :=
  if f.atomic then
    if f.subject = .super then ([superCall],[n]) else ([importCall],[n])
  else match f.steps with
  | [] => ([],[])
  | s :: _ =>
    if s.form = .arguments ∧ f.balance = -1 then ([cover],[n])
    else (callCall :: s.symbols,(n-s.width) :: s.sizes)

private theorem covered
    (p : Licensed c .CoverCallExpressionAndAsyncArrowHead env ts rest xs) :
    ∃ f, Closed ts f (-1) ∧ callShape f ts.length = ([cover],[ts.length]) := by
  obtain ⟨_,m,h⟩ := layout rfl p
  change _ ∈ [[memberCall,argumentCall]] at m
  cases List.mem_singleton.mp m
  cases h with
  | call _ lic more =>
    cases more with
    | @call _ _ args _ _ _ _ _ tail end' =>
      cases end'
      obtain ⟨f,ok⟩ := member lic
      have done' := ok.arg (Payload.arguments tail)
      rw [←p.span]
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      refine ⟨_,done',?_⟩
      unfold callShape
      rw [notAtomic ok.complete,done'.count]
      simp [Frame.add]

private theorem extend (p : Closed ts f n) (neg : n < 0)
    (q : Trailer ys s) (plain : s.starts = false) :
    Closed (ts ++ ys) (f.add s) (n - weight s) ∧ n - weight s < 0 ∧
      callShape (f.add s) (ts ++ ys).length = (callCall :: s.symbols,ts.length :: s.sizes) := by
  have next := p.append q plain
  refine ⟨next,by unfold weight;split <;> omega,?_⟩
  unfold callShape
  rw [notAtomic p.complete,next.count]
  have no : ¬ (s.form = .arguments ∧ n - weight s = -1) := by
    rintro ⟨eq,k⟩
    rw [weight,eq] at k
    simp at k
    omega
  change (if false then _ else if s.form = .arguments ∧ n - weight s = -1 then _ else _) = _
  simp [no,q.size]

private theorem parseCall (m : row ∈ rowsCall)
    (p : Fits c env row xs) (h : Supplied c xs rest) :
    ∃ f n, Closed (xs.flatMap Node.span) f n ∧ n < 0 ∧
      (row,xs.map width) = callShape f (xs.flatMap Node.span).length := by
  rcases List.mem_append.mp m with base|extra
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl
    · cases p with
      | call _ lic tail =>
        cases tail
        obtain ⟨_,ok,shape⟩ := covered lic
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,_,ok,by decide,shape.symm⟩
    · cases p with
      | call _ lic tail =>
        cases tail
        obtain ⟨_,ok,fast,origin⟩ := superInvocation lic
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,_,ok,by decide,by simp [callShape,fast,origin,width,Node.span]⟩
    · cases p with
      | call _ lic tail =>
        cases tail
        obtain ⟨_,ok,fast,origin⟩ := importInvocation lic
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,_,ok,by decide,by simp [callShape,fast,origin,width,Node.span]⟩
  · obtain ⟨f,_,rfl⟩ := List.mem_map.mp extra
    cases p with
    | call syn lic tail =>
      obtain ⟨_,mem,inner⟩ := layout syn lic
      obtain ⟨_,_,ok,neg,_⟩ := parseCall mem inner (lic.children syn)
      rw [lic.span] at ok
      obtain ⟨s,no,k,trailer,w⟩ := decode tail h.tail
      obtain ⟨next,lt,shape⟩ := extend ok neg trailer no
      refine ⟨_,_,next,lt,?_⟩
      rw [List.flatMap_cons,Node.span,shape,Step.symbols,k,no]
      simp [width,Node.span,w]
termination_by sizeOf xs
decreasing_by subst_vars;simp;omega


theorem call (p : Licensed c .CallExpression env ts rest xs) :
    ∃ f n, Closed ts f n ∧ n < 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  obtain ⟨_,_,q,lt,_⟩ := parseCall m h (p.children rfl)
  rw [p.span] at q
  exact ⟨_,_,q,lt⟩

theorem callExpression (c : Config) (n m d : Nat) : Safe c n m d .CallExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,_,i,_,h⟩ := parseCall l a (p.children rfl)
  obtain ⟨_,_,j,_,k⟩ := parseCall r b (q.children rfl)
  rw [p.span] at i h
  rw [q.span] at j k
  cases i.trace.unique j.trace
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (h.trans k.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 sizes)

private def newRows := [[memberCall],[Atom.word newWord,newCall]]

private def newShape (f : Frame) :=
  if f.balance = 0 then [memberCall] else [Atom.word newWord,newCall]

private theorem parseNew (m : row ∈ newRows) (p : Fits c env row xs) :
    ∃ f n, Closed (xs.flatMap Node.span) f n ∧ 0 ≤ n ∧ row = newShape f := by
  rcases List.mem_cons.mp m with rfl|m
  · cases p with
    | call _ lic tail =>
      cases tail
      obtain ⟨f,ok⟩ := member lic
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact ⟨_,_,ok,Int.le_refl _,by simp [newShape,ok.count]⟩
  · cases List.mem_singleton.mp m
    obtain ⟨_,_,rfl,k,h⟩ := Holes.stripWord p
    cases h with
    | call syn lic tail =>
      cases tail
      obtain ⟨_,mem,inner⟩ := layout syn lic
      obtain ⟨_,n,ok,ge,_⟩ := parseNew mem inner
      rw [lic.span] at ok
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,List.cons_append,
        List.nil_append]
      have q := ok.bump k
      exact ⟨_,_,q,by omega,by simp [newShape,q.count,show n + 1 ≠ 0 by omega]⟩
termination_by sizeOf xs
decreasing_by subst_vars;simp;omega

theorem new (p : Licensed c .NewExpression env ts rest xs) :
    ∃ f n, Closed ts f n ∧ 0 ≤ n := by
  obtain ⟨_,m,h⟩ := layout rfl p
  obtain ⟨_,_,q,ge,_⟩ := parseNew m h
  rw [p.span] at q
  exact ⟨_,_,q,ge⟩

theorem newExpression (c : Config) (n m d : Nat) : Safe c n m d .NewExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,_,i,_,h⟩ := parseNew l a
  obtain ⟨_,_,j,_,k⟩ := parseNew r b
  rw [p.span] at i
  rw [q.span] at j
  cases i.trace.unique j.trace
  cases h.trans k.symm
  have widths : newRows.all (Enclosure.determined c 0) = true := rfl
  exact bad.elim (fun h => h.1 rfl)
    (fun h => h.2.2 (Enclosure.widths a b (List.all_eq_true.mp widths _ l) (p.span.trans q.span.symm)))

end Ecma262.Runtime.SourceAgreement.Localization.Chains
