module

public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit
open ReferenceRecords
open ArgumentAudit (followed_assoc)

variable {δ : Dispatch}

def restricted (δ : Dispatch) (o : ObjectId) (key : Key) : Effect Bool :=
  followed (method δ o (.own key)) fun desc =>
    success (desc.any fun d => !d.configurable)

def mayDeclare (δ : Dispatch) (o : ObjectId) (key : Key) (fn : Bool) : Effect Bool :=
  followed (method δ o (.own key)) fun desc =>
    match desc with
    | none => method δ o .extensible
    | some prop =>
      if !fn || prop.configurable then success true
      else match prop.fields with
        | .data _ writable => success (writable && prop.enumerable)
        | .accessor .. => success false

theorem run_restricted (g : GlobalEnv) (n : JSString) :
    run δ (hasRestrictedGlobalProperty g n) = restricted δ g.object.object (.str n) := by
  simp only [hasRestrictedGlobalProperty,Bind.bind,pure,run_bind,run_invoke,restricted]
  congr 1; funext d; cases d <;> exact run_done _

theorem run_may_function (g : GlobalEnv) (n : JSString) :
    run δ (canDeclareGlobalFunction g n) = mayDeclare δ g.object.object (.str n) true := by
  simp only [canDeclareGlobalFunction,Bind.bind,pure,run_bind,run_invoke,mayDeclare]
  congr 1; funext d
  rcases d with _|⟨(⟨v,(_|_)⟩|⟨get,set⟩),enumerable,(_|_)⟩
  · exact run_invoke _ _
  all_goals exact run_done _

theorem run_may_variable (g : GlobalEnv) (n : JSString) :
    run δ (canDeclareGlobalVar g n) = mayDeclare δ g.object.object (.str n) false := by
  simp only [canDeclareGlobalVar,hasOwnProperty,Bind.bind,pure,run_bind,run_invoke,mayDeclare,
    followed_assoc,run_done,followed_success]
  congr 1; funext d
  cases d
  · exact run_invoke _ _
  · exact run_done _

def define (δ : Dispatch) (o : ObjectId) (k : Key) (desc : Descriptor) : Effect Unit :=
  followed (method δ o (.defineOwn k desc)) fun ok =>
    if ok then success () else failure .typeError

theorem run_define (o : ObjectId) (k : Key) (d : Descriptor) :
    run δ (definePropertyOrThrow o k d) = define δ o k d := by
  simp only [definePropertyOrThrow,checkSuccess,Bind.bind,run_bind,run_invoke,define]
  congr 1; funext ok; cases ok
  · exact run_raise _
  · exact run_done _

def assign (δ : Dispatch) (o : ObjectId) (k : Key) (x : Value) : Effect Unit :=
  followed (method δ o (.set k x (.object o))) fun _ => success ()

theorem run_assign (o : ObjectId) (k : Key) (v : Value) :
    run δ (set o k v false) = assign δ o k v := by
  simp only [set,Bind.bind,run_bind,run_invoke,assign]
  congr 1; funext ok; cases ok <;> exact run_done _

def descriptor (v : Value) (del : Bool) := fun (existing : Option Property) =>
  if existing.any (fun p => !p.configurable) then
    (⟨.data (some v) none,none,none⟩ : Descriptor)
  else ⟨.data (some v) (some true),some true,some del⟩

/-- A successful definition does not remove the Set step. In particular,
a Proxy trap can observe it or throw after the definition succeeded. -/
def publish (δ : Dispatch) (o : ObjectId) (k : Key) (v : Value) (del : Bool) : Effect Unit :=
  followed (method δ o (.own k)) fun current =>
  followed (define δ o k (descriptor v del current)) fun _ =>
  assign δ o k v

theorem run_function (g : GlobalEnv) (n : JSString) (v : Value) (del : Bool) :
    run δ (createGlobalFunctionBinding g n v del) =
      publish δ g.object.object (.str n) v del := by
  simp only [createGlobalFunctionBinding,Bind.bind,run_bind,run_invoke,run_define,run_assign,publish]
  congr 1; funext current
  rcases current with _|⟨_,_,(_|_)⟩ <;> rfl

/-- CreateGlobalVarBinding always calls IsExtensible. The subsequent
HasProperty belongs to InitializeBinding, even for a non-strict write. -/
def declare (δ : Dispatch) (o : ObjectId) (k : Key) (del : Bool) : Effect Unit :=
  followed (method δ o (.own k)) fun current =>
  followed (method δ o .extensible) fun extensible =>
  if current.isNone && extensible then
    followed (define δ o k ⟨.data (some .undefined) (some true),some true,some del⟩) fun _ =>
    followed (method δ o (.has k)) fun _ =>
    assign δ o k .undefined
  else success ()

theorem run_variable (g : GlobalEnv) (n : JSString) (del : Bool) :
    run δ (createGlobalVarBinding g n del) = declare δ g.object.object (.str n) del := by
  simp only [createGlobalVarBinding,hasOwnProperty,isExtensible,Bind.bind,pure,run_bind,run_invoke,
    followed_assoc,run_done,followed_success,declare]
  congr 1; funext current; congr 1; funext ext
  cases current <;> cases ext <;> try exact run_done _
  simp only [Option.isSome_none,Bool.not_false,Bool.true_and,ite_true,objectCreateMutable,
    objectInitialize,objectSetMutable,hasProperty,Bind.bind,run_bind,run_define,run_invoke,
    Bool.and_false,Bool.false_eq_true,ite_false,run_assign]
  rfl

theorem observed_write {g : GlobalEnv} {n : JSString} {v : Value} {del : Bool}
    (ok : Runs δ h (createGlobalFunctionBinding g n v del) final (.ok ())) :
    let o := g.object.object
    let k := Key.str n
    ∃ before desc after answer, method δ o (.own k) h before (.ok desc) ∧
      method δ o (.defineOwn k (descriptor v del desc)) before after (.ok true) ∧
      method δ o (.set k v (.object o)) after final (.ok answer) := by
  change run δ _ _ _ _ at ok
  rw [run_function,publish,followed_ok] at ok
  obtain ⟨before,desc,get,rest⟩ := ok
  obtain ⟨after,_,defined,written⟩ := followed_ok.mp rest
  obtain ⟨_,flag,defn,valid⟩ := followed_ok.mp defined
  obtain ⟨_,answer,set,rfl,_⟩ := followed_ok.mp written
  cases flag with
  | false => exact False.elim (by cases valid.2)
  | true =>
    obtain ⟨rfl,_⟩ := valid
    exact ⟨_,_,_,_,get,defn,set⟩

end Ecma262.Runtime.GlobalAudit
