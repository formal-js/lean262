module

public import Ecma262.Runtime.SourceAgreement.Localization.Chains.Call

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Chains
open Grammar Layouts Residual SourceRejection SourceCode

private def splitChain : List Step → List Step × Nat
  | [] => ([],0)
  | a :: rest =>
    if a.starts then (rest,a.width)
    else ((splitChain rest).1,(splitChain rest).2 + a.width)

private theorem split (p : Fragment ts ss) (tail : List Step) :
    splitChain (ss ++ tail) = (tail,ts.length) := by
  induction p with
  | start tr yes => simp [splitChain,tr.size,yes]
  | more _ tr no ih => simp [splitChain,no,ih,tr.size]

private theorem optionalMark (p : Fragment ts ss) (tail : List Step) :
    (ss ++ tail).any Step.starts = true := by
  induction p with
  | start _ yes => simp [yes]
  | more _ _ no ih => simp [no,ih]

private def classOf (f : Frame) :=
  if f.marked then optCall else if f.balance = 0 then memberCall else callCall

private def optionalShape (f : Frame) (n : Nat) : List Atom × List Nat :=
  let result := splitChain f.steps
  ([classOf {f with steps := result.1},optChain],[n-result.2,result.2])

private theorem attach (p : Trace pre f) (ready : f.ready) (q : Fragment ts ss) :
    Trace (pre ++ ts) (f.extend ss) ∧ (f.extend ss).ready ∧
      (f.extend ss).marked = true ∧
      optionalShape (f.extend ss) (pre ++ ts).length =
        ([classOf f,optChain],[pre.length,ts.length]) := by
  have marked : (f.extend ss).marked = true := optionalMark q _
  refine ⟨q.extend p ready,.inr ?_,marked,?_⟩
  · intro no
    rw [Frame.marked,no] at marked
    contradiction
  · simp [optionalShape,Frame.extend,split q]

private def optionalRows := [[memberCall,optChain],[callCall,optChain],[optCall,optChain]]

private theorem parseOpt (m : row ∈ optionalRows) (p : Fits c env row xs) :
    ∃ f, Trace (xs.flatMap Node.span) f ∧ f.ready ∧ f.marked = true ∧
      (row,xs.map width) = optionalShape f (xs.flatMap Node.span).length := by
  simp only [optionalRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases p with
    | call _ lic tail =>
      cases tail with
      | call _ more end' =>
        cases end'
        obtain ⟨_,ok⟩ := member lic
        obtain ⟨_,q⟩ := fragment more
        obtain ⟨p,r,s,e⟩ := attach ok.trace ok.ready q
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,p,r,s,by rw [e];simp [classOf,ok.plain,ok.count,width,Node.span]⟩
  · cases p with
    | call _ lic tail =>
      cases tail with
      | call _ more end' =>
        cases end'
        obtain ⟨_,_,ok,lt⟩ := call lic
        obtain ⟨_,q⟩ := fragment more
        obtain ⟨p,r,s,e⟩ := attach ok.trace ok.ready q
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,p,r,s,by rw [e];simp [classOf,ok.plain,ok.count,Int.ne_of_lt lt,width,Node.span]⟩
  · cases p with
    | call syn lic tail =>
      cases tail with
      | call _ more end' =>
        cases end'
        obtain ⟨_,mem,inner⟩ := layout syn lic
        obtain ⟨_,trace,ready,mark,_⟩ := parseOpt mem inner
        rw [lic.span] at trace
        obtain ⟨_,q⟩ := fragment more
        obtain ⟨p,r,s,e⟩ := attach trace ready q
        simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
        exact ⟨_,p,r,s,by rw [e];simp [classOf,mark,width,Node.span]⟩
termination_by sizeOf xs
decreasing_by subst_vars;simp;omega

theorem optionalExpression (c : Config) (n m d : Nat) : Safe c n m d .OptionalExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,i,_,_,h⟩ := parseOpt l a
  obtain ⟨_,j,_,_,k⟩ := parseOpt r b
  rw [p.span] at i h
  rw [q.span] at j k
  cases i.unique j
  obtain ⟨rfl,sizes⟩ := Prod.mk.inj (h.trans k.symm)
  exact bad.elim (fun h => h.1 rfl) (fun h => h.2.2 sizes)


private def lhsRows := [[newCall],[callCall],[optCall]]

private def lhsShape (f : Frame) :=
  if f.marked then [optCall] else if f.balance < 0 then [callCall] else [newCall]

private theorem parseLhs (m : row ∈ lhsRows) (p : Fits c env row xs) :
    ∃ f, Trace (xs.flatMap Node.span) f ∧ row = lhsShape f := by
  simp only [lhsRows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases p with
    | call _ lic tail =>
      cases tail
      obtain ⟨_,_,ok,ge⟩ := new lic
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact ⟨_,ok.trace,by simp [lhsShape,ok.plain,ok.count,Int.not_lt.mpr ge]⟩
  · cases p with
    | call _ lic tail =>
      cases tail
      obtain ⟨_,_,ok,lt⟩ := call lic
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact ⟨_,ok.trace,by simp [lhsShape,ok.plain,ok.count,lt]⟩
  · cases p with
    | call syn lic tail =>
      cases tail
      obtain ⟨_,mem,h⟩ := layout syn lic
      obtain ⟨_,ok,_,mark,_⟩ := parseOpt mem h
      rw [lic.span] at ok
      simp only [List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil]
      exact ⟨_,ok,by simp [lhsShape,mark]⟩

theorem leftHandSideExpression (c : Config) (n m d : Nat) :
    Safe c n m d .LeftHandSideExpression := by
  intro w bad
  obtain ⟨_,_,_,_,_,_,p,q,_,l,_,r,a,b,bad⟩ := bad
  obtain ⟨_,i,h⟩ := parseLhs l a
  obtain ⟨_,j,k⟩ := parseLhs r b
  rw [p.span] at i
  rw [q.span] at j
  cases i.unique j
  cases h.trans k.symm
  have widths : lhsRows.all (Enclosure.determined c 0) = true := rfl
  exact bad.elim (fun h => h.1 rfl)
    (fun h => h.2.2 (Enclosure.widths a b (List.all_eq_true.mp widths _ l) (p.span.trans q.span.symm)))


def selected : NT → Bool
  | .OptionalChain | .MemberExpression | .NewExpression | .CallExpression | .OptionalExpression | .LeftHandSideExpression => true
  | _ => false

theorem selectedSound (yes : selected nt = true) : Safe c n m d nt := by
  unfold selected at yes
  split at yes
  · exact optionalChain _ _ _ _
  · exact memberExpression _ _ _ _
  · exact newExpression _ _ _ _
  · exact callExpression _ _ _ _
  · exact optionalExpression _ _ _ _
  · exact leftHandSideExpression _ _ _ _
  · contradiction

def active (c : Config) (n m d : Nat) :=
  (Prefixes.active c n m d).filter fun nt => !selected nt

theorem disagreement (h : ¬Agreement entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      ∀ n m d, Located (entry.config f) n m d tokens (active (entry.config f) n m d) := by
  obtain ⟨_,_,_,_,lex,p,bad⟩ := Prefixes.disagreement h
  exact ⟨_,_,_,_,lex,p,fun n m d => (bad n m d).refine _ fun _ yes => selectedSound yes⟩

end Ecma262.Runtime.SourceAgreement.Localization.Chains
