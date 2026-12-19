module

public import Ecma262.Runtime.DynamicEarlyAuditAssembly
public import Ecma262.Runtime.DynamicEarlyAuditJoinedProject

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Compare
open Grammar ASI LexicalDeterminism Chart.Failure

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def token (p s : Source) : Token := ⟨s,containsLT p,p⟩

/-- A copied token conflicts with an insertion even when the two
remaining token streams end at different closing parentheses. -/
theorem opposite
    (ctx : lexicalContext c .FormalParameters args before false r t)
    (step : Longest c (chooseGoal false r t) src chunk tail)
    (x : Completes c .FormalParameters args before (token pending chunk :: xs) (false :: ms))
    (probe : lookaheadAtInsertion c .FormalParameters args before false pending src other)
    (y : Completes c .FormalParameters args before (token pending other :: ys) (true :: false :: ns))
    (stable : chunk = other → Stable (token pending chunk) xs ys) : False := by
  obtain ⟨_,_,copy,paths,_⟩ := x
  cases copy with
  | copy keep next =>
    obtain ⟨_,ok⟩ := paths.first
    have possible := show allowed c .FormalParameters args before (token pending chunk) _ from
      ⟨_,_,_,ok⟩
    have eq := lookaheadAtInsertion.fixed ctx step possible probe
    subst other
    obtain ⟨_,_,insert,paths',_⟩ := y
    cases insert with
    | insert site _ =>
      cases site with
      | restricted permitted allowed =>
        exact keep (restricted_forces rfl paths' permitted allowed (stable rfl).symm)
      | offending bad _ =>
        rcases allow_after rfl ok next with hit|⟨impossible,_⟩
        · exact bad (allow_transport rfl hit (stable rfl))
        · contradiction


structure Frame (c : Config) (args : List Argument) (whole pre ys : Grammar.Stream)
    (ns : List Bool) : Prop where
  complete : Completes c .FormalParameters args pre ys ns
  extent : ∃ ts, whole = pre ++ ts ∧ Cuts.Mask ts ns ∧ written ns ts = ys

theorem Frame.inside (h : Frame c args whole pre ys ns) : pre <+: whole := by
  obtain ⟨_,eq,_⟩ := h.extent
  exact ⟨_,eq.symm⟩

end Ecma262.Runtime.DynamicEarlyAudit.Compare
