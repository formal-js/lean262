module

public import Ecma262.Runtime.ReferenceRecords

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.OptionalAudit

open ReferenceRecords

variable {δ : Dispatch} {r : Realm} {h final : Heap} {v : Value} {source post : Operand}

/-- The private name comes from the running context even if the base
was an ordinary object from another Realm. No private field is read here. -/
def privateKey (base : Value) (name : JSString) : Effect Operand := fun h after out =>
  ∃ ctx env p, h.contexts.head? = some ctx ∧ ctx.privateEnv = some env ∧
    EnvironmentRecords.PrivateLookup name env p ∧ after = h ∧
    out = .ok (privateRef base p none true)

/-- ChainEvaluation for the four supported suffix forms. Identifier
StringValue can also be unavailable. Computed keys retain the actual
value of the expression until it is used as a property key. -/
def step (δ : Dispatch) (r : Realm) (base : Value) (ref : Operand) :
    ChainStep → Effect Operand
  | .call args tail =>
    followed (followed (receiver ref) fun recv =>
      followed (run δ args) fun actual =>
      followed (slot Cell.callable base) fun callable =>
        if callable then followed (if tail then releaseFrame else success ()) fun _ =>
          dispatchCall δ base recv actual
        else failure .typeError) fun result => success (.value result)
  | .computed key strict =>
    followed (evaluateValue δ r key) fun raw => success (property base raw none strict)
  | .named name strict => success (property base (.string name) none strict)
  | .unavailableName _ => unavailable
  | .privateName name => privateKey base name

theorem run_step (base : Value) (ref : Operand) (suffix : ChainStep) :
    run δ (chainEvaluation r base ref suffix) = step δ r base ref suffix := by
  cases suffix
  case call =>
    simp only [chainEvaluation,step,Bind.bind,pure,run_bind,run_evaluateCall,run_done]
  case computed key strict =>
    simp only [chainEvaluation,step,evaluatePropertyAccessWithExpressionKey,Bind.bind,pure,
      run_bind,run_eval,run_done]
    funext ini fin out
    apply propext
    simp [followed,success,property]
    grind
  case named => exact run_done _
  case unavailableName =>
    simp only [chainEvaluation,unavailableProperty,Bind.bind,pure,run_bind,run_missing]
    funext ini fin out
    simp [step,followed,unavailable]
  case privateName =>
    simp only [chainEvaluation,Bind.bind,pure,run_bind,run_done,step]
    funext ini fin out
    apply propext
    simp [followed,run,EnvironmentRecords.private_reference_iff,success,privateKey,privateRef]
    grind

/-- The receiver is insensitive to a change of [[ReferencedName]]
caused by GetValue, including a change with observable side effects. -/
theorem stable (read : Runs δ h (readOperand r source) final (.ok (v,post)))
    (suffix : ChainStep) : chainEvaluation r v post suffix = chainEvaluation r v source suffix := by
  cases suffix <;> simp only [chainEvaluation,evaluateCall,receiver_stable read]

private theorem after_read (x : Operand) (k : Value → Operand → Evaluation)
    (agree : ∀ {h f v post}, Runs δ h (readOperand r x) f (.ok (v,post)) → k v post = k v x) :
    followed (run δ (readOperand r x)) (fun (pair : Value × Operand) => run δ (k pair.1 pair.2)) =
    followed (run δ (getValue r x)) (fun val => run δ (k val x)) := by
  funext ini fin out
  apply propext
  simp only [followed,run,value_error,value_ok]
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨mid,⟨base,y⟩,read,rest⟩
    exact ⟨mid,base,⟨y,read⟩,agree read ▸ rest⟩
  · rintro ⟨mid,base,⟨y,read⟩,rest⟩
    exact ⟨mid,(base,y),read,(agree read).symm ▸ rest⟩

/-- An extension always evaluates the previous chain and takes GetValue.
There is no short circuit between contiguous suffixes. -/
def extend (δ : Dispatch) (r : Realm) (previous : Effect Operand) (suffix : ChainStep) :
    Effect Operand :=
  followed previous fun ref =>
    followed (valueOf δ r ref) fun value => step δ r value ref suffix

theorem run_extend (previous : Evaluation) (suffix : ChainStep) :
    run δ (extendChain r previous suffix) = extend δ r (run δ previous) suffix := by
  simp only [extendChain,Bind.bind,run_bind,extend]
  congr 1
  funext ref
  change followed _ (fun (pair : Value × Operand) => run δ (chainEvaluation r pair.1 pair.2 suffix)) = _
  rw [after_read (r := r) ref (fun x y => chainEvaluation r x y suffix) (fun read => stable read suffix)]
  simp only [run_value,run_step]

/-- The non-empty chain encoded by the left-recursive productions. -/
def chain (δ : Dispatch) (r : Realm) (value : Value) (ref : Operand) (first : ChainStep)
    (rest : List ChainStep) : Effect Operand :=
  rest.foldl (extend δ r) (step δ r value ref first)

theorem chain_snoc (base : Value) (ref : Operand) (first suffix : ChainStep)
    (rest : List ChainStep) :
    chain δ r base ref first (rest ++ [suffix]) =
      extend δ r (chain δ r base ref first rest) suffix := by
  simp [chain]

theorem run_fold (previous : Evaluation) (rest : List ChainStep) :
    run δ (rest.foldl (extendChain r) previous) =
      rest.foldl (extend δ r) (run δ previous) := by
  induction rest generalizing previous with
  | nil => rfl
  | cons next remaining ih => rw [List.foldl_cons,List.foldl_cons,ih,run_extend]

def guarded (δ : Dispatch) (r : Realm) (first : ChainStep) (rest : List ChainStep)
    (value : Value) (ref : Operand) : Effect Operand :=
  if value = .undefined ∨ value = .null then success (.value .undefined)
  else chain δ r value ref first rest

/-- Runtime Semantics: Evaluation of OptionalExpression, for an arbitrary
base (including another OptionalExpression), arbitrary chain length, and
both normal and abrupt completions. The guard is applied just once. -/
theorem evaluation (base : Evaluation) (first : ChainStep) (rest : List ChainStep) :
    run δ (optionalChain r base first rest) =
      followed (run δ base) fun ref =>
        followed (valueOf δ r ref) fun value => guarded δ r first rest value ref := by
  simp only [optionalChain,Bind.bind,pure,run_bind]
  congr 1
  funext ref
  let k := fun (val : Value) (src : Operand) =>
    if val = .undefined ∨ val = .null then Program.done (Operand.value .undefined)
    else rest.foldl (extendChain r) (chainEvaluation r val src first)
  change followed _ (fun (pair : Value × Operand) => run δ (k pair.1 pair.2)) = _
  have same : ∀ {h f x y}, Runs δ h (readOperand r ref) f (.ok (x,y)) → k x y = k x ref := by
    intro h f x y read
    simp only [k,stable read first]
  rw [after_read ref k same]
  simp only [k,run_value,run_if,run_done,run_fold,run_step,guarded,chain]

theorem value_base (value : Value) (first : ChainStep) (rest : List ChainStep) :
    run δ (optionalChain r (.done (.value value)) first rest) =
      guarded δ r first rest value (.value value) := by
  rw [evaluation,run_done,followed_success,valueOf,ReferenceRecords.get,followed_success,followed_success]

/-- No keys, private resolution, argument list or subsequent suffix can
run after a nullish value. This also holds for unresolved oversized names. -/
theorem skip (first : ChainStep) (rest : List ChainStep)
    (nullish : v = .undefined ∨ v = .null) :
    Runs δ h (optionalChain r (.done (.value v)) first rest) final out ↔
      final = h ∧ out = .ok (.value .undefined) := by
  change run δ _ _ _ _ ↔ _
  rw [value_base,guarded,ite_eq_left nullish]
  rfl

theorem skip_after_get (first : ChainStep) (rest : List ChainStep)
    (base : Evaluation) (baseRun : Runs δ h base mid (.ok source))
    (read : Runs δ mid (getValue r source) final (.ok v))
    (nullish : v = .undefined ∨ v = .null) :
    Runs δ h (optionalChain r base first rest) final (.ok (.value .undefined)) := by
  change run δ _ _ _ _
  rw [evaluation,followed_ok]
  refine ⟨_,_,baseRun,?_⟩
  rw [← run_value,followed_ok]
  refine ⟨_,_,read,?_⟩
  rw [guarded,ite_eq_left nullish]
  exact ⟨rfl,rfl⟩

/-- Neither falsiness nor the Annex B [[IsHTMLDDA]] slot affects the
guard. This equivalence includes the order and effects of the chosen chain. -/
theorem proceed (first : ChainStep) (rest : List ChainStep) (defined : v ≠ .undefined)
    (nonnull : v ≠ .null) :
    run δ (optionalChain r (.done (.value v)) first rest) =
      chain δ r v (.value v) first rest := by
  rw [value_base,guarded,ite_eq_right (not_or.mpr ⟨defined,nonnull⟩)]

theorem abrupt (base : Evaluation) (first : ChainStep) (rest : List ChainStep) :
    Runs δ h (optionalChain r base first rest) final (.error err) ↔
      Runs δ h base final (.error err) ∨
      ∃ mid ref, Runs δ h base mid (.ok ref) ∧
        (Runs δ mid (getValue r ref) final (.error err) ∨
        ∃ after value, Runs δ mid (getValue r ref) after (.ok value) ∧
          value ≠ .undefined ∧ value ≠ .null ∧
          chain δ r value ref first rest after final (.error err)) := by
  change run δ _ _ _ _ ↔ _
  rw [evaluation,followed_error]
  simp only [followed_error,← run_value,run]
  refine or_congr Iff.rfl (exists_congr fun mid => exists_congr fun ref => and_congr_right fun _ =>
    or_congr Iff.rfl (exists_congr fun after => exists_congr fun value => and_congr_right fun _ => ?_))
  unfold guarded
  split
  · simp [success]; grind
  · grind

end Ecma262.Runtime.OptionalAudit
