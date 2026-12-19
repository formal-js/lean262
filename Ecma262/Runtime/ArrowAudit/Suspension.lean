module

public import Ecma262.Runtime.ArrowAudit.Closure
public import Ecma262.Runtime.SimpleAudit.Suspension

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open ScriptSyntax

private def Immediate (p : Program α) : Prop :=
  ∀ δ h final point resume, ¬ Suspends δ h p final point resume

private theorem seq {p : Program α} {k : α → Program β} (first : Immediate p)
    (next : ∀ x, Immediate (k x)) : Immediate (Program.bind p k) := by
  intro δ h after point resume stop
  rcases SimpleAudit.split_suspension stop with ⟨_,bad,_⟩ | ⟨_,_,_,bad⟩
  · exact first _ _ _ _ _ bad
  · exact next _ _ _ _ _ _ bad

private theorem finish (res : Outcome α) : Immediate (Program.endWith res) := by
  intro δ h final point resume stop
  cases stop

private def safe : {α : Type} → Command α → Bool
  | _,.suspendAt _ | _,.yieldValue _ => false
  | _,_ => true

private theorem issue {cmd : Command α} (ok : safe cmd) : Immediate (.issue cmd) := by
  intro δ h final point resume stop
  cases stop with
  | step _ last => cases last
  | here | yielded => contradiction

private theorem ctx : Immediate currentContext :=
  seq (issue rfl) (fun _ => issue rfl)

private theorem define (o : ObjectId) (key : Key) (d : Descriptor) :
    Immediate (definePropertyOrThrow o key d) := by
  unfold definePropertyOrThrow checkSuccess
  refine seq (issue rfl) ?_
  intro ok
  cases ok <;> exact finish _

private theorem create (t : OrdinaryFunctionSyntax) (proto : ObjectId)
    (env : EnvId) (priv : Option PrivateEnv) :
    Immediate (ordinaryFunctionCreate proto t.source t.params t.body t.strict true env priv
      t.asynchronous (some t.path) t.sourceFlags) := by
  unfold ordinaryFunctionCreate
  refine seq ctx fun _ => ?_
  refine seq (finish _) fun _ => ?_
  refine seq (issue rfl) fun _ => ?_
  refine seq (issue rfl) fun _ => ?_
  exact seq (define _ _ _) fun _ => finish _

private theorem visible (name : Key ⊕ PrivateName) : Immediate (functionName name) := by
  rcases name with (_|k)|_
  · exact finish _
  · unfold functionName
    refine seq (issue rfl) ?_
    intro desc
    cases desc
    · exact finish _
    · exact issue rfl
  · exact finish _

private theorem assign (o : ObjectId) (name : Key ⊕ PrivateName) :
    Immediate (setFunctionName o name) := by
  unfold setFunctionName
  refine seq (visible name) fun _ => ?_
  refine seq (finish _) fun _ => ?_
  refine seq (issue rfl) fun c => ?_
  split
  · exact seq (issue rfl) fun _ => define _ _ _
  · exact seq (issue rfl) fun _ => define _ _ _
  · exact define _ _ _

/-- Even the async variant does not start the asynchronous computation
until it is called. A missing required slot or unavailable string
result cannot become a suspension. -/
theorem no_suspend {name : Option (Key ⊕ PrivateName)} (t : OrdinaryFunctionSyntax) :
    ¬ Suspends δ h (instantiateArrowFunctionExpression t name) final point resume := by
  suffices proof : Immediate (instantiateArrowFunctionExpression t name) from proof _ _ _ _ _
  unfold instantiateArrowFunctionExpression
  refine seq ctx fun _ => ?_
  refine seq (issue rfl) fun _ => ?_
  exact seq (create t _ _ _) fun _ => seq (assign _ _) fun _ => finish _

theorem expression_no_suspend (t : OrdinaryFunctionSyntax) :
    ¬ Suspends δ h ((arrowExpression t).eval r) final point resume := by
  intro stop
  rcases SimpleAudit.split_suspension stop with ⟨_,bad,_⟩ | ⟨_,_,_,bad⟩
  · exact no_suspend _ bad
  · cases bad

end Ecma262.Runtime.ArrowAudit
