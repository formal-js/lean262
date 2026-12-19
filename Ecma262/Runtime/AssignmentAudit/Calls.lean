module

public import Ecma262.Runtime.AssignmentAudit.Meaning

@[expose] public section

namespace Ecma262.Runtime.AssignmentAudit
open Grammar ScriptSyntax LogicalAudit ReferenceRecords

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {op rhs f args : Node} {kind : Op} {ts span : Stream} {ρ inner env : Env}
    {x y : Syntax.Expr} {items : List IR.Arg}

def callTarget (ts : Stream) (ρ inner env : Env) (f args : Node) : Node :=
  .production .LeftHandSideExpression ts ρ [.production .CallExpression ts inner
    [.production .CallMemberExpression ts env [f,args]]]

theorem compile_call
    (first : compile r opts f (0::0::0::path) cfg false = .ok (.expr x))
    (second : compile r opts args (1::0::0::path) cfg false = .ok (.part (.arguments items))) :
    compile r opts (callTarget ts ρ inner env f args) path cfg false =
      .ok (.expr (CallAudit.translated r cfg opts.legacyCallTargets false x items)) := by
  unfold callTarget
  apply compile_chain (by decide)
  have call : compile r opts (.production .CallMemberExpression ts env [f,args])
      (0::0::path) cfg false =
      .ok (.expr (CallAudit.translated r cfg opts.legacyCallTargets false x items)) := by
    unfold compile at first second
    have kids : DestructuringAudit.children r opts cfg (0::0::path) .CallMemberExpression false [f,args] =
        .ok [.expr x,.part (.arguments items)] := by
      simp only [DestructuringAudit.children,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,
        List.mapM_cons,List.mapM_nil,Nat.reduceAdd,Bool.false_and,Bool.and_false,first,second]
      rfl
    conv =>
      lhs; whnf; arg 2
      change DestructuringAudit.children r opts cfg (0::0::path) .CallMemberExpression false [f,args]
      rw [kids]
    rfl
  conv =>
    lhs; whnf; arg 2
    change DestructuringAudit.children r opts cfg (0::path) .CallExpression false
      [.production .CallMemberExpression ts env [f,args]]
    unfold DestructuringAudit.children
    simp only [Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
      Bool.false_and,Bool.and_false]
    tactic => unfold compile at call; rw [call]
  rfl

def callAllowed (r : Realm) (opts : Options) (cfg : Config) : Op → Bool
  | .logical _ => false
  | _ => (r.browser || opts.legacyCallTargets) && !cfg.strict

theorem call_allowed (kind : Op) :
    kind.allowed (target r opts cfg (callTarget ts ρ inner env f args)) =
      callAllowed r opts cfg kind := by
  have static : target r opts cfg (callTarget ts ρ inner env f args) =
      CallAudit.target r cfg opts.legacyCallTargets :=
    (CallAudit.static_target ts ts inner env [f,args] f).2.1
  rw [static,CallAudit.target]
  cases kind <;> unfold callAllowed <;> cases ((r.browser || opts.legacyCallTargets) && !cfg.strict) <;> rfl

/-- A call used as a target is never a tail call. Only a non-strict
legacy plain or compound assignment can reach it. Its normal completion
must be replaced by ReferenceError before any RHS evaluation. -/
theorem call_assignment (middle : Operator kind op) (symbol : rhs.symbol = some .AssignmentExpression)
    (first : compile r opts f (0::0::0::0::path) cfg false = .ok (.expr x))
    (second : compile r opts args (1::0::0::0::path) cfg false = .ok (.part (.arguments items)))
    (right : compile r opts rhs (2::path) cfg false = .ok (.expr y)) :
    let expr := tree span env (callTarget ts ρ inner env f args) op rhs
    if callAllowed r opts cfg kind then
      CompilesTo r opts cfg path tail expr (fun δ =>
        followed (CallAudit.call δ r cfg.strict false (x.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items)))
          fun _ => ReferenceRecords.failure .referenceError)
    else compile r opts expr path cfg tail = .error .syntaxError := by
  let lhs := callTarget ts ρ inner env f args
  let ev := CallAudit.translated r cfg opts.legacyCallTargets false x items
  have shape : Form lhs op rhs kind := ⟨rfl,middle,symbol⟩
  have ordinary : Direct lhs kind := by cases kind <;> first | trivial | rfl
  have static : target r opts cfg lhs = ev.target :=
    (CallAudit.static_target ts ts inner env [f,args] f).2.1
  have allowed : kind.allowed (target r opts cfg lhs) = callAllowed r opts cfg kind :=
    call_allowed kind
  dsimp only
  split
  · rename_i ok
    have valid := allowed.trans ok
    have targetOK := static ▸ valid
    have web : ev.target = .webCompat := by
      change CallAudit.target r cfg opts.legacyCallTargets = _
      unfold CallAudit.target
      cases kind <;> simp only [callAllowed] at ok <;> first | contradiction | rw [ok]; rfl
    have eq (δ : Dispatch) : kind.effects δ r ev y =
        followed (CallAudit.call δ r cfg.strict false (x.eval r) (argumentListEvaluation r (IR.Arg.denoteAll r items)))
          fun _ => ReferenceRecords.failure .referenceError := by
      rw [← program,legacy web targetOK]
      change followed (run δ (CallAudit.evaluate _ _ _ _ _)) _ = _
      rw [CallAudit.run_evaluate,CallAudit.valueResult,CallAudit.followed_assoc]
      simp only [followed_success]
      rfl
    simp only [← eq]
    exact corresponds shape ordinary (compile_call first second) right valid targetOK
  · rename_i bad
    exact invalid shape ordinary (allowed.trans (Bool.eq_false_iff.mpr bad))

end Ecma262.Runtime.AssignmentAudit
