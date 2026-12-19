module

public import Ecma262.Runtime.TemplateSites.Suspension
public import Ecma262.Runtime.DynamicAudit.Eval
public import Ecma262.Runtime.SourceSuccess

@[expose] public section

namespace Ecma262.Runtime.TemplateSites
open Grammar TemplateAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {δ : Dispatch} {h mid next final : Heap} {r other : Realm}
    {tree : Node} {body : BodyCode} {direct strict legacy : Bool}
    {i j : Nat} {path : List Nat}

/-- Even if the parser returns structurally equal trees for identical
text, two successful ParseScript calls install different records. -/
theorem repeated_script {p : Program α}
    (a : Runs δ h (parseScript r text host opts) mid (.ok (.ok i)))
    (middle : Runs δ mid p next answer)
    (b : Runs δ next (parseScript other text' host' opts') final (.ok (.ok j)))
    (left right : List Nat) :
    key (scriptContext r i) left ≠ key (scriptContext other j) right := by
  obtain ⟨_,_,_,issued⟩ := SourceSuccess.script a
  obtain ⟨_,_,fresh,_⟩ := SourceSuccess.script b
  have live : next.scripts i ≠ none := by
    have found := (history middle).scripts issued
    exact fun eq => Option.some_ne_none _ (found.symm.trans eq)
  have ne : i ≠ j := by rintro rfl; exact live fresh
  intro same
  have eq : 2*i = 2*j := congrArg TemplateSite.root same
  omega

/-- Parsing eval text creates fresh parse nodes on each invocation.
The root is allocated after environment creation, which leaves the
dynamic counter unchanged. -/
def fresh (h : Heap) := 2*h.dynamicRootCount+1

def frame (r : Realm) (h : Heap) (caller : ExecutionContext) (lex vars : EnvId)
    (direct : Bool) : ExecutionContext :=
  {realm := r,origin := caller.origin,lexical := some lex,variableEnv := some vars,
   privateEnv := if direct then caller.privateEnv else none,templateRoot := fresh h}

def allocated (r : Realm) (h : Heap) (caller : ExecutionContext) (lex : EnvId) (direct : Bool) :=
  let outer := if direct then caller.lexical else some r.globalEnv
  let new := EnvironmentRecords.store h lex (.declarative (.create outer))
  {new with dynamicRootCount := h.dynamicRootCount+1}

theorem eval_frame (has : tree.contains .TemplateLiteral = true)
    (run : Runs δ h (evalScript r tree body strict direct legacy) final result) :
    ∃ caller lex vars, h.contexts.head? = some caller ∧ h.envs lex = none ∧
      let ctx := frame r h caller lex vars direct
      Runs δ (allocated r h caller lex direct) (withContext ctx
        (DynamicAudit.frameBody r tree body ctx vars lex strict legacy)) final result := by
  unfold evalScript at run
  obtain ⟨caller,top,read⟩ := EnvironmentRecords.context_iff.mp run
  obtain ⟨_,_,new,after⟩ := Conventions.steps_iff.mp read
  obtain ⟨id,free,rfl,rfl⟩ := EnvironmentRecords.fresh_iff.mp new
  dsimp only [Conventions.continueWith] at after
  simp only [has,ite_true] at after
  cases strict <;> cases direct
  all_goals
    first
    | obtain ⟨vars,_,tail⟩ := EnvironmentRecords.required_iff.mp after
    | dsimp only [pure,Program.done,Bind.bind,Program.bind] at after; have tail := after
    obtain ⟨_,_,new,more⟩ := Conventions.steps_iff.mp tail
    obtain ⟨rfl,rfl⟩ := (dynamic δ _ _ _).mp new
    first
    | exact ⟨caller,id,id,top,free,more⟩
    | exact ⟨caller,id,r.globalEnv,top,free,more⟩
    | exact ⟨caller,id,vars,top,free,more⟩

theorem eval_increases (has : tree.contains .TemplateLiteral = true)
    (run : Runs δ h (evalScript r tree body strict direct legacy) final result) :
    h.dynamicRootCount < final.dynamicRootCount := by
  obtain ⟨_,_,_,_,_,tail⟩ := eval_frame has run
  exact (history tail).count

theorem repeated_eval {p : Program α} {tree' : Node}
    (has : tree.contains .TemplateLiteral = true)
    (a : Runs δ h (evalScript r tree body strict direct legacy) mid result)
    (middle : Runs δ mid p next answer)
    (has' : tree'.contains .TemplateLiteral = true)
    (b : Runs δ next (evalScript other tree' body' strict' direct' legacy') final result') :
    fresh h < fresh next ∧ fresh next < fresh final := by
  have x := eval_increases has a
  have y : mid.dynamicRootCount ≤ next.dynamicRootCount := (history middle).count
  have z := eval_increases has' b
  unfold fresh; omega

theorem script_eval (h : Heap) (r : Realm) (i : Nat) :
    (scriptContext r i).templateRoot ≠ fresh h := by
  change 2*i ≠ 2*h.dynamicRootCount+1
  omega

end Ecma262.Runtime.TemplateSites
