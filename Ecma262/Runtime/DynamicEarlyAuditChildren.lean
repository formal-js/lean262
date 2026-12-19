module

public import Ecma262.Runtime.DynamicEarlyAuditShape
public import Ecma262.Runtime.DynamicEarlyAuditAlignment
public import Ecma262.Runtime.DynamicEarlyAuditMask

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode ASI LegacyAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

private theorem ordinary {k : DynamicKind}
    (h : Refines c (.production k.expressionGoal ts ρ xs) y) :
    ∃ ys, y = .production k.expressionGoal ts ρ ys ∧ RefinesChildren c xs ys := by
  cases k <;> simp only [DynamicKind.expressionGoal] at h ⊢ <;> cases h with
  | unchanged => exact ⟨_,rfl,Ecma262.Grammar.RefinesChildren.refl ..⟩
  | production below => exact ⟨_,rfl,below⟩
  | assignment _ _ check => simp [Supplemental.assignmentContext] at check

private theorem split_front (front : List Node) (mask : List Bool)
    (r : RefinesChildren c (front ++ back) ys) :
    ∃ pre tail, ys = pre ++ tail ∧ RefinesChildren c back tail ∧
      restored mask ys = restored mask pre ++
        restored (mask.drop (front.flatMap Node.span).length) tail ∧
      ((restored mask pre).filter (·.symbol.isSome)).length =
        (front.filter (·.symbol.isSome)).length := by
  induction front generalizing mask ys with
  | nil => exact ⟨[],ys,rfl,r,rfl,rfl⟩
  | cons a front ih =>
    rw [List.cons_append] at r
    cases r with
    | @cons _ b _ rest h next =>
      obtain ⟨pre,tail,rfl,q,eq,len⟩ := ih (mask.drop b.span.length) next
      have sym : (restoreSpans mask b).symbol = a.symbol := by
        rw [h.symbol]; cases b <;> rfl
      refine ⟨b :: pre,tail,rfl,q,?_,?_⟩
      · simp only [restored,List.cons_append,eq,List.flatMap_cons,List.length_append,
          h.span,List.drop_drop]
      · simp only [restored,List.filter_cons,sym]
        split <;> simp only [List.length_cons,len]

namespace RawShape

variable {c : Config} {k : DynamicKind} {out : Grammar.Stream} {xs : List Node}
    (s : RawShape c k out xs)

def paramTail (mask : List Bool) := mask.drop (s.before.flatMap Node.span).length
def bodyTail (mask : List Bool) := ((s.paramTail mask).drop s.params.length).drop 2

private theorem result (mask : List Bool) (pre : List Node)
    (small : (pre.filter (·.symbol.isSome)).length ≤ 1)
    (rp : Refines c s.p p') (rb : Refines c s.b b')
    (e : Node)
    (children : e.children = pre ++ restored (s.paramTail mask)
      [p',.terminal [s.right],.terminal [s.openBrace],b',.terminal [s.closeBrace]]) :
    DynamicEarlyAudit.operands e = some
      (restoreSpans (s.paramTail mask) p',restoreSpans (s.bodyTail mask) b') := by
  have sp : p'.span = s.params := rp.span.symm
  have ps : (restoreSpans (s.paramTail mask) p').symbol = some .FormalParameters := by
    have eq := rp.symbol.symm
    cases p' <;> exact eq
  have bs : (restoreSpans (s.bodyTail mask) b').symbol = some k.bodyGoal := by
    have eq := rb.symbol.symm
    cases b' <;> exact eq
  have right (m : List Bool) (t : Token) : restoreSpans m (.terminal [t]) = .terminal [t] := rfl
  have drop2 (m : List Bool) : (m.drop 1).drop 1 = m.drop 2 := by rw [List.drop_drop]
  unfold bodyTail at bs ⊢
  unfold DynamicEarlyAudit.operands
  rw [children,List.filter_append]
  simp only [restored,right,sp,show ∀ t, (Node.terminal [t]).span.length = 1 from fun _ => rfl,
    drop2,List.filter_cons,ps,bs,Option.isSome_some,show ∀ t, (Node.terminal [t]).symbol = none
      from fun _ => rfl,Option.isSome_none,List.filter_nil,ite_true,Bool.false_eq_true,ite_false]
  generalize pre.filter (·.symbol.isSome) = keep at small ⊢
  cases keep with
  | nil => rfl
  | cons x tail =>
    cases tail
    · rfl
    · simp at small

/-- The expression's two operand subtrees have the independent
refinement obligations of the corresponding fragments. Their ASI
masks start at the boundary set by the original augmented tokens. -/
theorem expression (mask : List Bool)
    (refined : FullyRefines c (.production k.expressionGoal out ρ xs) expr) :
    ∃ p' b', FullyRefines c s.p p' ∧ FullyRefines c s.b b' ∧
      DynamicEarlyAudit.operands (restoreSpans mask expr) = some
        (restoreSpans (s.paramTail mask) p',restoreSpans (s.bodyTail mask) b') := by
  obtain ⟨ys,rfl,below⟩ := ordinary (k := k) refined.refines
  have full := ((Supplemental.complete_iff _).mp refined.complete).2
  simp only [Node.children] at full
  rw [s.shape] at below
  obtain ⟨pre,tail,eq,steps,rest,len⟩ := split_front _ mask below
  simp only [middle,after,List.cons_append,List.nil_append] at steps
  cases steps with
  | cons rp next =>
    cases next with
    | cons a next =>
      cases a
      cases next with
      | cons b next =>
        cases b
        cases next with
        | cons rb next =>
          cases next with
          | cons last next =>
            cases last
            cases next
            refine ⟨_,_,⟨rp,full _ ?_⟩,⟨rb,full _ ?_⟩,?_⟩
            · rw [eq]; exact List.mem_append_right _ (.head _)
            · rw [eq]; exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))
            · apply s.result mask (restored mask pre) (by rw [len]; exact s.before_small) rp rb
              rw [LegacyAudit.production]
              exact rest

end RawShape

end Ecma262.Runtime.DynamicEarlyAudit
