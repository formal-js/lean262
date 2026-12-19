module

public import Ecma262.Runtime.CallAudit.Core

@[expose] public section

namespace Ecma262.Runtime.CallAudit
open Grammar ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h mid final : Heap} {strict tail : Bool}
    {callee : Evaluation} {fn recv : Value} {args : Arguments} {actual : List Value}
    {result : Outcome Value} {out : Outcome Operand} {source : Operand} {id : EnvId}

theorem valueResult_iff {p : Effect Value} :
    valueResult p h final out ↔ ∃ answer, p h final answer ∧ out = answer.map Operand.value := by
  constructor
  · rintro (⟨_,v,ok,rfl,rfl⟩|⟨err,fail,rfl⟩)
    · exact ⟨_,ok,rfl⟩
    · exact ⟨_,fail,rfl⟩
  · rintro ⟨(_|_),step,rfl⟩
    · exact .inr ⟨_,step,rfl⟩
    · exact .inl ⟨_,_,step,rfl,rfl⟩

/-- Callee evaluation and GetValue each have their own abrupt exit.
Only two normal completions can reach either call path, preserving
the original reference for the direct-eval test and receiver. -/
theorem evaluation_iff :
    Runs δ h (evaluate r strict tail callee args) final out ↔
    (∃ err, Runs δ h callee final (.error err) ∧ out = .error err) ∨
    ∃ evaluated ref, Runs δ h callee evaluated (.ok ref) ∧
      ((∃ err, Runs δ evaluated (getValue r ref) final (.error err) ∧ out = .error err) ∨
       ∃ read fn, Runs δ evaluated (getValue r ref) read (.ok fn) ∧
         ∃ answer, after δ r strict tail args ref fn read final answer ∧
           out = answer.map Operand.value) := by
  change run δ _ _ _ _ ↔ _
  rw [run_evaluate,valueResult_iff,call]
  simp only [← run_value]
  constructor
  · rintro ⟨_,(⟨_,_,ev,⟨_,_,get,step⟩|⟨_,fail,rfl⟩⟩|⟨_,fail,rfl⟩),rfl⟩
    · exact .inr ⟨_,_,ev,.inr ⟨_,_,get,_,step,rfl⟩⟩
    · exact .inr ⟨_,_,ev,.inl ⟨_,fail,rfl⟩⟩
    · exact .inl ⟨_,fail,rfl⟩
  · rintro (⟨_,fail,rfl⟩|⟨_,_,ev,⟨_,fail,rfl⟩|⟨_,_,get,_,step,rfl⟩⟩)
    · exact ⟨_,.inr ⟨_,fail,rfl⟩,rfl⟩
    · exact ⟨_,.inl ⟨_,_,ev,.inr ⟨_,fail,rfl⟩⟩,rfl⟩
    · exact ⟨_,.inl ⟨_,_,ev,.inl ⟨_,_,get,step⟩⟩,rfl⟩

/-- Empty is a test on the evaluated list, not the source syntax.
A failing later argument wins even if the first argument is present.
No callability test, tail-call preparation or WithBaseObject is in this path. -/
theorem direct_iff_ecma (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (sortPolicy : Option Sort.Policy) (test : direct r source fn = true) :
    let d := ecmaDispatch initial opts host sortPolicy
    after d r strict tail args source fn h final result ↔
      (∃ err, Runs d h args final (.error err) ∧ result = .error err) ∨
      (Runs d h args final (.ok []) ∧ result = .ok .undefined) ∨
      ∃ ready v rest, Runs d h args ready (.ok (v :: rest)) ∧
        Runs d ready (performEval r v strict true opts) final result := by
  intro d
  rw [after,test,ite_eq_left rfl]
  constructor
  · rintro (⟨ready,(_|⟨v,rest⟩),argsOk,run⟩|⟨_,err,eq⟩)
    · obtain ⟨rfl,rfl⟩ := run
      exact .inr (.inl ⟨argsOk,rfl⟩)
    · rw [directArgs,command_ecma] at run
      exact .inr (.inr ⟨_,_,_,argsOk,run⟩)
    · exact .inl ⟨_,err,eq⟩
  · rintro (⟨_,fail,rfl⟩|⟨ok,rfl⟩|⟨ready,v,rest,ok,ran⟩)
    · exact .inr ⟨_,fail,rfl⟩
    · exact .inl ⟨_,[],ok,rfl,rfl⟩
    · refine .inl ⟨_,v :: rest,ok,?_⟩
      rw [directArgs,command_ecma]
      exact ran

/-- The post-argument heap determines callability. A failed check does
not release a tail frame. A callable target receives the prepared stack
whether its method ultimately returns or throws. -/
def handoff (δ : Dispatch) (fn recv : Value) (actual : List Value) (tail : Bool) : Effect Value :=
  match fn with
  | .object o => fun h final out => ∃ cell, h.objects o = some cell ∧
    (if cell.callable then method δ o (.call recv actual) (caller tail h) final out
     else ReferenceRecords.failure .typeError h final out)
  | _ => ReferenceRecords.failure .typeError

theorem after_arguments (fn recv : Value) (actual : List Value) (tail : Bool) :
    (followed (slot Cell.callable fn) fun ok =>
      if ok then followed (if tail then releaseFrame else success ()) fun _ =>
        dispatchCall δ fn recv actual
      else ReferenceRecords.failure .typeError) = handoff δ fn recv actual tail := by
  cases fn <;> try exact followed_success _ _
  case object o =>
    funext h final out
    apply propext
    cases found : h.objects o with
    | some cell =>
      rw [dispatch_at found]
      simp only [handoff,found,Option.some.injEq]
      exact ⟨fun ok => ⟨_,rfl,ok⟩,fun ⟨_,eq,ok⟩ => eq ▸ ok⟩
    | none => simp [handoff,slot,objectSlot,found,followed]

theorem ordinary_iff (test : direct r source fn = false) :
    after δ r strict tail args source fn h final result ↔
      ∃ recv, receiver source h h (.ok recv) ∧
        ((∃ err, Runs δ h args final (.error err) ∧ result = .error err) ∨
          ∃ ready actual, Runs δ h args ready (.ok actual) ∧
            handoff δ fn recv actual tail ready final result) := by
  simp only [after,test,Bool.false_eq_true,ite_false,ordinary,after_arguments]
  constructor
  · rintro (⟨first,v,this,rest⟩|⟨_,err,_⟩)
    · have eq : first = h := by
        rcases source with _|⟨(_|_|_),_⟩ <;> simp [receiver,success,unavailable] at this <;> grind
      subst first
      exact ⟨v,this,rest.symm⟩
    · rcases source with _|⟨(_|_|_),_⟩ <;> simp [receiver,success,unavailable] at err
  · rintro ⟨v,this,rest⟩
    exact .inl ⟨h,v,this,rest.symm⟩

theorem property_path (base : Value) (key : Value ⊕ PrivateName) (this : Option Value)
    (s : Bool) :
    after δ r strict tail args (.ref ⟨.property base key this,s⟩) fn =
      followed (run δ args) fun actual => handoff δ fn (this.getD base) actual tail := by
  simp only [after,direct,Bool.false_eq_true,ite_false,ordinary,receiver,followed_success,
    after_arguments]

theorem binding_path {name : JSString} (s : Bool)
    (indirect : name ≠ lit "eval" ∨ fn ≠ .object r.evalFunction) :
    after δ r strict tail args (.ref ⟨.binding id name,s⟩) fn h final result ↔
      ∃ env, h.envs id = some env ∧
        followed (run δ args) (fun actual => handoff δ fn env.withBaseObject actual tail)
          h final result := by
  have test : direct r (.ref ⟨.binding id name,s⟩) fn = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨⟨ref,eq,_,same⟩,obj⟩ := direct_iff.mp yes
    cases eq
    exact indirect.elim (fun diff => diff same) (fun diff => diff obj)
  rw [ordinary_iff test]
  simp only [receiver,Except.ok.injEq,true_and]
  constructor
  · rintro ⟨_,⟨_,found,rfl⟩,out⟩
    exact ⟨_,found,out.symm⟩
  · rintro ⟨_,found,out⟩
    exact ⟨_,⟨_,found,rfl⟩,out.symm⟩

end Ecma262.Runtime.CallAudit
