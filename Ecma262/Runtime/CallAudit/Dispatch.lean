module

public import Ecma262.Runtime.CallAudit.Effects

@[expose] public section

namespace Ecma262.Runtime.CallAudit
open Grammar ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {result : Outcome Value}
    {strict tail : Bool} {fn : ObjectId} {cell : Cell} {args : Arguments}
    {actual : List Value} {recv : Value} {callee : Evaluation}

/-- Ordinary calls of an eval intrinsic enter the built-in's own realm,
drop caller strictness, and expose thrown errors through the built-in
boundary. This includes an alias or property equal to the local %eval%
and a binding named eval whose value is another realm's intrinsic. -/
theorem indirect_eval (initial : Realm) (opts : ScriptSyntax.Options) (host : Host)
    (policy : Option Sort.Policy)
    (found : h.objects fn = some cell) (kind : cell.flavor = .builtin .eval)
    (owner : cell.realm = some r) (callable : cell.callable = true) :
    let d := ecmaDispatch initial opts host policy
    handoff d (.object fn) recv actual tail h final result ↔
      Runs d (caller tail h)
        (withContext {realm := r,function := some fn}
          (exposeThrow r (performEval r (argument actual 0) false false opts))) final result := by
  intro d
  let p := withContext {realm := r,function := some fn}
    (exposeThrow r (performEval r (argument actual 0) false false opts))
  have retained : (caller tail h).objects fn = some cell := by cases tail <;> exact found
  have chosen : d.body (caller tail h).contexts fn cell (.call recv actual) = some p := by
    simp only [d,ecmaDispatch,runtimeDispatch,kind,builtinBody,owner,Option.map_some]
    rfl
  rw [handoff]
  constructor
  · rintro ⟨c,has,step⟩
    cases Option.some.inj (has.symm.trans found)
    rw [callable,ite_eq_left rfl] at step
    obtain ⟨c',body,read,method,run⟩ := step
    cases Option.some.inj (read.symm.trans retained)
    cases Option.some.inj (method.symm.trans chosen)
    exact run
  · intro run
    refine ⟨_,found,?_⟩
    rw [callable,ite_eq_left rfl]
    exact ⟨_,p,retained,chosen,run⟩

/-- EvaluateNew passes the constructor itself as newTarget, with no
tail-call preparation. Failed constructor checks retain the heap after
argument evaluation. -/
def construct (δ : Dispatch) (ctor : Value) (actual : List Value) : Effect Value :=
  match ctor with
  | .object o => fun h final out => ∃ c, h.objects o = some c ∧
    (if c.constructor then
      followed (method δ o (.construct actual o)) (fun x => success (.object x)) h final out
     else ReferenceRecords.failure .typeError h final out)
  | _ => ReferenceRecords.failure .typeError

theorem constructor_dispatch (ctor : Value) (actual : List Value) :
    (followed (slot Cell.constructor ctor) fun ok =>
      if ok then followed (invokeConstructor δ ctor actual none) fun obj => success (.object obj)
      else ReferenceRecords.failure .typeError) = construct δ ctor actual := by
  cases ctor <;> try exact followed_success _ _
  case object o =>
    funext h final out
    apply propext
    have test {cell : Cell} (found : h.objects o = some cell) :
        slot Cell.constructor (.object o) h = success cell.constructor h := by
      funext m res
      exact propext (object_at found)
    cases found : h.objects o with
    | none => simp [slot,objectSlot,found,followed,construct]
    | some c =>
      simp only [followed,test found,construct,found,Option.some.injEq]
      simp only [success,Except.ok.injEq,reduceCtorEq,and_false,false_and,exists_false,or_false]
      constructor
      · rintro ⟨_,_,⟨rfl,rfl⟩,ok⟩
        exact ⟨_,rfl,by cases flag : c.constructor <;> rw [flag] at ok <;> exact ok⟩
      · rintro ⟨_,rfl,ok⟩
        exact ⟨_,_,⟨rfl,rfl⟩,by cases flag : c.constructor <;> rw [flag] at ok <;> exact ok⟩

def newObject (δ : Dispatch) (r : Realm) (callee : Evaluation) (args : Arguments) : Effect Value :=
  followed (evaluateValue δ r callee) fun ctor =>
  followed (run δ args) fun actual =>
    construct δ ctor actual

theorem run_new :
    run δ (evaluateNew r callee args) = newObject δ r callee args := by
  simp only [run_evaluateNew,newObject,constructor_dispatch]

theorem new_iff :
    Runs δ h (evaluateNew r callee args) final result ↔
      (∃ err, Runs δ h callee final (.error err) ∧ result = .error err) ∨
      ∃ evaluated ref, Runs δ h callee evaluated (.ok ref) ∧
        ((∃ err, Runs δ evaluated (getValue r ref) final (.error err) ∧ result = .error err) ∨
        ∃ read ctor, Runs δ evaluated (getValue r ref) read (.ok ctor) ∧
          ((∃ err, Runs δ read args final (.error err) ∧ result = .error err) ∨
            ∃ ready actual, Runs δ read args ready (.ok actual) ∧
              construct δ ctor actual ready final result)) := by
  change run δ _ _ _ _ ↔ _
  rw [run_new,newObject,evaluateValue,followed_assoc]
  simp only [←run_value,followed,run]
  grind

theorem no_arguments (r : Realm) (callee : Evaluation) :
    newObject δ r callee (.done []) =
      followed (evaluateValue δ r callee) (fun ctor => construct δ ctor []) := by
  simp only [newObject,run_done,followed_success]

end Ecma262.Runtime.CallAudit
