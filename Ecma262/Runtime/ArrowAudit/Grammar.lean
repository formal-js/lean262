module

public import Ecma262.Runtime.ArrowAudit.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ParameterAudit ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The replacement of the covered async header includes its keyword,
but only the ArrowFormalParameters node is installed on the function.
The ordinary arrow, in contrast, keeps ArrowParameters in its entirety. -/
inductive Shape : NT → Node → Node → Node → Node → Prop where
  | ordinary (params : Layout .ArrowParameters f) (body : Body false b)
      (token : t.text.map Fin.val = [61,62]) (line : t.lineBefore = false) :
      Shape .ArrowFunction
        (.production .ArrowFunction ts ρ [f.node .ArrowParameters,.terminal [t],b])
        (f.node .ArrowParameters) (f.node .ArrowParameters) b
  | direct (params : Layout .AsyncArrowBindingIdentifier f) (body : Body true b)
      (word : w.text.map Fin.val = [97,115,121,110,99])
      (token : t.text.map Fin.val = [61,62]) (line : t.lineBefore = false) :
      Shape .AsyncArrowFunction
        (.production .AsyncArrowFunction ts ρ [.terminal [w],f.node .AsyncArrowBindingIdentifier,.terminal [t],b])
        (f.node .AsyncArrowBindingIdentifier) (f.node .AsyncArrowBindingIdentifier) b
  | covered (params : Layout .ArrowFormalParameters f) (body : Body true b)
      (word : spelling w = [97,115,121,110,99])
      (token : t.text.map Fin.val = [61,62]) (line : t.lineBefore = false) :
      Shape .AsyncArrowFunction
        (.production .AsyncArrowFunction ts ρ
          [.production .AsyncArrowHead a σ [.terminal w,f.node .ArrowFormalParameters],.terminal [t],b])
        (.production .AsyncArrowHead a σ [.terminal w,f.node .ArrowFormalParameters])
        (f.node .ArrowFormalParameters) b

def HasShape (nt : NT) (node : Node) : Prop := ∃ head params b, Shape nt node head params b

variable {c : Config} {ρ σ : Env} {ts rest span es ps : Stream}
  {a b d tree : Node} {r : Rule} {f : Frame} {w t : Token}

private theorem ordinary_head (rule : r ∈ productions c .ArrowParameters)
    (p : Derivation c (productions c) σ r.rhs ts rest)
    (step : Refines c (.production .ArrowParameters ps σ p.forest) tree)
    (complete : fullyRefined tree = true) (mask : List Bool) :
    Form .ArrowParameters (restoreSpans mask tree) := by
  change _ ∈ rulesArrowParameters at rule
  simp only [rulesArrowParameters,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases p with
    | call _ _ _ _ z =>
      cases z
      exact Layout.restore (Layout.direct ⟨_,_,_⟩) step mask
  · cases p with
    | call _ _ _ _ z =>
      cases z
      exact covered rfl step complete mask

private theorem async_head (rule : r ∈ productions c .AsyncArrowBindingIdentifier)
    (p : Derivation c (productions c) σ r.rhs ts rest)
    (step : Refines c (.production .AsyncArrowBindingIdentifier ps σ p.forest) tree)
    (mask : List Bool) :
    Form .AsyncArrowBindingIdentifier (restoreSpans mask tree) := by
  change _ ∈ rulesAsyncArrowBindingIdentifier at rule
  simp only [rulesAsyncArrowBindingIdentifier,List.mem_singleton] at rule
  subst r
  cases p with
  | call _ _ _ _ z =>
    cases z
    exact Layout.restore (Layout.asyncId ⟨_,_,_⟩) step mask

private theorem async_direct (step : Refines c
    (.production .AsyncArrowFunction span ρ [.terminal [w],a,.terminal [t],b]) tree) :
    ∃ x y, tree = .production .AsyncArrowFunction span ρ [.terminal [w],x,.terminal [t],y] ∧
      Refines c a x ∧ Refines c b y := by
  generalize eq : [.terminal [w],a,.terminal [t],b] = ns at step
  cases step with
  | unchanged => cases eq; exact ⟨_,_,rfl,.unchanged,.unchanged⟩
  | production below =>
    cases eq
    cases below with
    | cons kw more =>
      cases kw
      cases more with
      | cons hd afterHead =>
        cases afterHead with
        | cons tok afterTok =>
          cases tok
          cases afterTok with
          | cons body done => cases done; exact ⟨_,_,rfl,hd,body⟩
  | asyncArrow => simp at eq
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

private theorem unresolved (kind : a.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (complete : fullyRefined (.production .AsyncArrowFunction span ρ [a,.terminal [t],b])) : False := by
  have clear := (Supplemental.complete_iff _).mp complete
  simp [Supplemental.request,kind] at clear

private theorem async_cover (kind : a.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (step : Refines c (.production .AsyncArrowFunction span ρ [a,.terminal [t],b]) tree)
    (complete : fullyRefined tree) (mask : List Bool) :
    ∃ x y, tree = .production .AsyncArrowFunction span ρ [x,.terminal [t],y] ∧
      Form .AsyncArrowHead (restoreSpans mask x) ∧ Refines c b y := by
  generalize eq : [a,.terminal [t],b] = ns at step
  cases step with
  | unchanged => cases eq; exact (unresolved kind complete).elim
  | production below =>
    cases eq
    cases below with
    | cons head tail =>
      cases tail with
      | cons marker more =>
        cases marker
        cases more with
        | cons last done =>
          cases done
          rw [head.symbol] at kind
          exact (unresolved kind complete).elim
  | asyncArrow _ _ _ parse sub body =>
    cases eq
    obtain ⟨_,eq,layout⟩ := generated parse (by decide)
    rw [eq] at sub
    exact ⟨_,_,rfl,layout.restore sub mask,body⟩
  | assignment _ _ use => simp [Supplemental.assignmentContext] at use

theorem generated_ordinary (rule : r ∈ productions c .ArrowFunction)
    (p : Derivation c (productions c) ρ r.rhs ts rest)
    (step : Refines c (.production .ArrowFunction span ρ p.forest) tree)
    (complete : fullyRefined tree) (mask : List Bool) :
    HasShape .ArrowFunction (restoreSpans mask tree) := by
  change _ ∈ rulesArrowFunction at rule
  simp only [rulesArrowFunction,List.mem_singleton] at rule
  subst r
  cases p with
  | call paramRule _ param _ next =>
    cases next with
    | noLT same tail =>
      cases tail with
      | @word _ _ _ _ _ t token more =>
        cases more with
        | call bodyRule _ code _ z =>
          cases z
          simp only [Derivation.forest] at step
          obtain ⟨x,_,y,rfl,ps,tok,bd⟩ := three (by decide) step
          cases tok
          have done := ((Supplemental.complete_iff _).mp complete).2 _ (List.mem_cons_self ..)
          obtain ⟨f,eq,params⟩ := ordinary_head paramRule param ps done mask
          have body := body_rule false bodyRule code bd ((mask.drop x.span.length).drop 1)
          change HasShape .ArrowFunction (.production _ _ _ [restoreSpans mask x,.terminal [t],
            restoreSpans ((mask.drop x.span.length).drop 1) y])
          rw [eq]
          exact ⟨_,_,_,.ordinary params body token (by simpa [sameLine] using same)⟩

theorem generated_async (rule : r ∈ productions c .AsyncArrowFunction)
    (p : Derivation c (productions c) ρ r.rhs ts rest)
    (step : Refines c (.production .AsyncArrowFunction span ρ p.forest) tree)
    (complete : fullyRefined tree) (mask : List Bool) :
    HasShape .AsyncArrowFunction (restoreSpans mask tree) := by
  change _ ∈ rulesAsyncArrowFunction at rule
  simp only [rulesAsyncArrowFunction,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases p with
    | @word _ _ _ _ _ w word next =>
      cases next with
      | noLT _ rest =>
        cases rest with
        | call paramRule _ param _ more =>
          cases more with
          | noLT same tail =>
            cases tail with
            | @word _ _ _ _ _ t token extra =>
              cases extra with
              | call bodyRule _ code _ z =>
                cases z
                simp only [Derivation.forest] at step
                obtain ⟨x,y,rfl,ps,bd⟩ := async_direct step
                obtain ⟨_,eq,params⟩ := async_head paramRule param ps (mask.drop 1)
                have body := body_rule true bodyRule code bd
                  (((mask.drop 1).drop x.span.length).drop 1)
                change HasShape _ (.production _ _ _ [.terminal [w],restoreSpans (mask.drop 1) x,
                  .terminal [t],restoreSpans (((mask.drop 1).drop x.span.length).drop 1) y])
                rw [eq]
                exact ⟨_,_,_,.direct params body word token (by simpa [sameLine] using same)⟩
  · cases p with
    | call _ _ _ _ next =>
      cases next with
      | noLT same tail =>
        cases tail with
        | @word _ _ _ _ _ t token more =>
          cases more with
          | call bodyRule _ code _ z =>
            cases z
            simp only [Derivation.forest] at step
            obtain ⟨x,y,rfl,⟨f,eq,layout⟩,bd⟩ := async_cover rfl step complete mask
            have body := body_rule true bodyRule code bd ((mask.drop x.span.length).drop 1)
            change HasShape _ (.production _ _ _ [restoreSpans mask x,.terminal [t],
              restoreSpans ((mask.drop x.span.length).drop 1) y])
            rw [eq]
            cases layout with
            | asyncHead word params =>
              exact ⟨_,_,_,.covered params body word token (by simpa [sameLine] using same)⟩

/-- The mask is arbitrary. In particular it can be the actual mask for
the entire source or the corresponding suffix at a nested arrow. -/
theorem generated (parse : Parse c nt args ts)
    (goal : nt = .ArrowFunction ∨ nt = .AsyncArrowFunction)
    (refined : FullyRefines c (root parse) tree) (mask : List Bool) :
    HasShape nt (restoreSpans mask tree) := by
  cases parse with
  | call rule _ sub _ z =>
    cases z
    rcases goal with rfl|rfl
    · exact generated_ordinary rule sub refined.refines refined.complete mask
    · exact generated_async rule sub refined.refines refined.complete mask

theorem from_text (parse : RefinedText c nt args source tree)
    (goal : nt = .ArrowFunction ∨ nt = .AsyncArrowFunction) :
    HasShape nt tree := by
  cases parse with
  | parsed _ p _ ref => exact generated p goal ref _

end Ecma262.Runtime.ArrowAudit
