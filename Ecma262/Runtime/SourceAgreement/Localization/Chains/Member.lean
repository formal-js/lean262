module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Bases

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Residual

private def prop := command .SuperProperty
private def metaProp := Atom.call .MetaProperty []
private def constructorRow := [Atom.word newWord,memberCall,argumentCall]
private def additional (f : Form) := memberCall :: segment false f
private def forms : List Form := [.index,.name,.template,.privateName]
private def splits := [[primaryCall],[prop],[metaProp],constructorRow] ++ forms.map additional

private theorem projected (c : Config) (m : row ∈ rows c .MemberExpression) :
    row ∈ splits := by
  change row ∈ [[primaryCall],additional .index,additional .name,additional .template,
    [prop],[metaProp],constructorRow,additional .privateName] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private def memberShape (f : Frame) (n : Nat) : List Atom × List Nat :=
  if f.atomic then
    if f.subject = .super then ([prop],[n]) else ([metaProp],[n])
  else match f.steps with
  | [] => ([primaryCall],[n])
  | s :: _ =>
    if s.form = .arguments then (constructorRow,[1,n - s.width - 1,s.width])
    else (memberCall :: s.symbols,(n-s.width) :: s.sizes)

private theorem construct (p : Closed ts f 0) (q : Payload ys .arguments)
    (e : spellingOf t = newWord) :
    Closed (t :: (ts ++ ys)) ((f.add ⟨.arguments,false,ys.length⟩).bump) 0 ∧
      memberShape ((f.add ⟨.arguments,false,ys.length⟩).bump) (t :: (ts ++ ys)).length =
        (constructorRow,[1,ts.length,ys.length]) := by
  have no : ((f.add ⟨.arguments,false,ys.length⟩).bump).atomic = false :=
    notAtomic (s := ⟨.arguments,false,ys.length⟩) p.complete
  refine ⟨(p.arg q).bump e,?_⟩
  unfold memberShape
  rw [no]
  simp [Frame.bump,Frame.add]
  omega

private theorem parseMember (m : row ∈ rows c .MemberExpression)
    (p : Fits c env row xs) (h : Supplied c xs rest) :
    ∃ f, Closed (xs.flatMap Node.span) f 0 ∧
      (row,xs.map width) = memberShape f (xs.flatMap Node.span).length := by
  rcases List.mem_append.mp (projected c m) with base|extra
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl|rfl|rfl|rfl
    · cases p with
      | call _ lic tail =>
        cases tail
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,primaryTrace lic,rfl⟩
    · cases p with
      | call _ lic tail =>
        cases tail
        obtain ⟨_,ok,fast,origin⟩ := superProperty lic
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,ok,by simp [memberShape,fast,origin,width,Node.span]⟩
    · cases p with
      | call _ lic tail =>
        cases tail
        obtain ⟨_,ok,fast,origin⟩ := metaProperty lic
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,ok,by simp [memberShape,fast,origin,width,Node.span]⟩
    · unfold constructorRow at p
      obtain ⟨t,_,rfl,e,a⟩ := Holes.stripWord p
      cases a with
      | call syn lic tail =>
        obtain ⟨_,mem,inner⟩ := layout syn lic
        obtain ⟨_,ok,_⟩ := parseMember mem inner (lic.children syn)
        rw [lic.span] at ok
        cases tail with
        | call _ args end' =>
          cases end'
          obtain ⟨done',eq⟩ := construct ok (Payload.arguments args) e
          simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil,List.cons_append,
            List.nil_append]
          exact ⟨_,done',eq.symm⟩
  · obtain ⟨f,choice,rfl⟩ := List.mem_map.mp extra
    unfold additional memberCall command at p
    cases p with
    | call syn lic tail =>
      obtain ⟨_,mem,inner⟩ := layout syn lic
      obtain ⟨_,ok,_⟩ := parseMember mem inner (lic.children syn)
      rw [lic.span] at ok
      obtain ⟨s,no,k,trailer,w⟩ := decode tail h.tail
      have notArg : f ≠ .arguments := by
        rintro rfl
        exact (show Form.arguments ∉ forms from by decide) choice
      have zero : weight s = 0 := by simp [weight,k,notArg]
      have done' := ok.append trailer no
      rw [zero,Int.sub_zero] at done'
      refine ⟨_,done',?_⟩
      unfold memberShape
      rw [notAtomic ok.complete]
      have size := trailer.size
      simp [Frame.add,k,notArg,Step.symbols,no,w,width,Node.span,size,additional]
termination_by sizeOf xs
decreasing_by all_goals subst_vars <;> simp <;> omega


theorem member (p : Licensed c .MemberExpression env ts rest xs) :
    ∃ f, Closed ts f 0 := by
  obtain ⟨_,m,h⟩ := layout rfl p
  obtain ⟨_,q,_⟩ := parseMember m h (p.children rfl)
  rw [p.span] at q
  exact ⟨_,q⟩

theorem memberExpression (c : Config) (n m d : Nat) : Safe c n m d .MemberExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,i,h⟩ := parseMember l a (p.children rfl)
  obtain ⟨_,j,k⟩ := parseMember r b (q.children rfl)
  rw [p.span] at i h
  rw [q.span] at j k
  cases i.trace.unique j.trace
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (h.trans k.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 sizes)

end Ecma262.Runtime.SourceAgreement.Localization.Chains
