module

public import Ecma262.Runtime.StatementAudit.Assembly
public import Ecma262.Runtime.StatementAudit.Paths

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax ReferenceRecords

/-- Normal completion visits every item. Every other completion has a
first abrupt item preceded by a normally completing prefix. -/
def execution (δ : Dispatch) (r : Realm) (parts : List ScriptBody) : Effect Completion :=
  let xs := parts.map (·.run r)
  fun h final result => match result with
    | .ok (.normal v) => Through δ h none xs final v
    | _ => Stopped δ h xs none final result

variable {δ : Dispatch} {r : Realm} {opts : Options}
    {parts : List ScriptBody} {body : ScriptBody} {n : Node} {c : Config}

theorem execution_eq :
    run δ (sequence (parts.map (·.run r))) = execution δ r parts := by
  funext h final result
  exact propext sequence_iff

def finish (p : Effect Completion) :=
  followed p fun c => success (GlobalAudit.fill c)

theorem Assembly.effect (plan : Assembly c r opts n body parts) :
    finish (run δ (body.run r)) = finish (execution δ r parts) := by
  rw [← execution_eq]
  cases plan with
  | empty =>
    change finish (run δ (.done (.normal (some .undefined)))) = finish (run δ (.done (.normal none)))
    simp only [finish,run_done,followed_success]
    rfl
  | body =>
    simp only [ScriptBody.list,ScriptBody.run,IR.Stmt.denote,IR.Stmt.denoteAll_eq,List.map_map,
      Function.comp_def]

def evaluate (δ : Dispatch) (r : Realm) (id : Nat) (body : ScriptBody)
    (parts : List ScriptBody) : Effect Completion :=
  let work := followed (GlobalAudit.instantiate δ r (body.denote r)) fun _ =>
    finish (execution δ r parts)
  fun h final out => ∃ m,
    ArgumentAudit.inspect work (LoopAudit.reify r) (GlobalAudit.entered h r id) m out ∧
    final = {m with contexts := h.contexts}

theorem evaluated (plan : Assembly c r opts n body parts) (δ : Dispatch) (id : Nat) :
    GlobalAudit.evaluation δ r id (body.denote r) = evaluate δ r id body parts := by
  unfold evaluate
  rw [← plan.effect]
  rfl

/-- Starting with a successful ParseScript run, recover the accepted
grammar tree and the actual list of statements. All finite executions of
the stored record, and only those executions, satisfy the declaration
checks, the item-by-item relation and restoration of the caller. -/
theorem record {h stored : Heap} {text : SourceText} {id : Nat}
    (ok : Runs δ h (parseScript r text host opts) stored (.ok (.ok id))) :
    ∃ n body parts, SourceCode.Accepted .script (sourceFeatures r opts) text.pointsOf n ∧
      h.scripts id = none ∧ stored.scripts id = some ⟨r,n,host⟩ ∧
      Assembly {annexB := r.browser} r opts n body parts ∧
      ∀ (δ' : Dispatch) (start : Heap), start.scripts id = some ⟨r,n,host⟩ →
        run δ' (evaluateScriptRecord id opts) start = evaluate δ' r id body parts start := by
  obtain ⟨n,body,valid,fresh,found,compiled,parts,plan⟩ := parsed ok
  refine ⟨n,body,parts,valid,fresh,found,plan,?_⟩
  intro δ' start same
  funext final out
  rw [← evaluated plan]
  exact propext (GlobalAudit.evaluated (δ := δ') (opts := opts) (b := body) (record := ⟨r,n,host⟩) (result := out) (f := final) same compiled)

end Ecma262.Runtime.StatementAudit
