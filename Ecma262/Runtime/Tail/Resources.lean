module

public import Ecma262.Runtime.ReferenceRecords.Dispatch
public import Ecma262.Runtime.GlobalAudit.Evaluation

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources
open ReferenceRecords
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {δ : Dispatch} {h f : Heap} {c : ExecutionContext}
  {stack : ContextStack} {out : Outcome α}

/-- State visible to the realm, function, and ScriptOrModule queries
between the release and the next context push. -/
structure Identity where
  realm : Realm
  fn : Option ObjectId
  source : Option ScriptOrModule

def identity (c : ExecutionContext) : Identity := ⟨c.realm,c.function,c.origin⟩
def Identity.logical (i : Identity) : ExecutionContext :=
  {realm := i.realm,function := i.fn,origin := i.source}

theorem preparation (current : h.contexts = c :: stack) :
    Runs δ h prepareForTailCall f result ↔
      f = {h with contexts := (identity c).logical :: stack} ∧ result = .ok () := by
  change run δ _ _ _ _ ↔ _
  rw [run_prepare]
  simp only [releaseFrame,current,releaseTop,identity,Identity.logical]

theorem discarded (current : h.contexts = c :: stack)
    (steps : Runs δ h prepareForTailCall f result) :
    result = .ok () ∧ ∃ top, f.contexts = top :: stack ∧
      top.realm = c.realm ∧ top.function = c.function ∧
      getActiveScriptOrModule f.contexts = getActiveScriptOrModule h.contexts ∧
      top.lexical = none ∧ top.variableEnv = none ∧ top.privateEnv = none ∧
      top.generator = none ∧ top.templateRoot = 0 ∧ top.legacyFunctions = [] := by
  obtain ⟨rfl,rfl⟩ := (preparation current).mp steps
  rw [current]
  exact ⟨rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The complete finite sequence of preparations, pushes and restorations
surrounding a body. The contexts are ordered from caller to callee.
Each link represents entry with no intervening effects. -/
def chain (p : Program α) : List ExecutionContext → Program α
  | [] => p
  | x :: xs => do
    prepareForTailCall
    withContext x (chain p xs)

def logical (c : ExecutionContext) (rest : ContextStack) :
    List ExecutionContext → ContextStack
  | [] => c :: rest
  | x :: xs => logical x ((identity c).logical :: rest) xs

theorem chain_iff (current : h.contexts = c :: stack) (p : Program α)
    (x : ExecutionContext) (xs : List ExecutionContext) :
    Runs δ h (chain p (x :: xs)) f out ↔
      ∃ m, Runs δ {h with contexts := logical c stack (x :: xs)} p m out ∧
        f = {m with contexts := releaseTop h.contexts} := by
  induction xs generalizing c stack h x f with
  | nil =>
    change run δ _ _ _ _ ↔ _
    simp only [chain,Bind.bind,run_bind,run_prepare]
    rw [show followed releaseFrame (fun _ => run δ (withContext x p)) h f out ↔
      run δ (withContext x p) (caller true h) f out from releaseFrame_iff true _]
    simp only [run,GlobalAudit.restored,caller,ite_true,current,releaseTop,logical,identity,
      Identity.logical]
  | cons y ys ih =>
    change run δ _ _ _ _ ↔ _
    rw [chain]
    change run δ (Program.bind prepareForTailCall (fun _ => withContext x _)) _ _ _ ↔ _
    rw [run_bind,run_prepare]
    exact (releaseFrame_iff true (run δ (withContext x (chain p (y :: ys))))).trans (by
      rw [run,GlobalAudit.restored]
      let next := {h with contexts := x :: releaseTop h.contexts}
      have eq : next.contexts = x :: (identity c).logical :: stack := by
        simp [next,current,releaseTop,identity,Identity.logical]
      change (∃ m, Runs δ next (chain p (y :: ys)) m out ∧
        f = {m with contexts := releaseTop h.contexts}) ↔ _
      simp only [ih (h := next) (f := _) eq y]
      constructor
      · rintro ⟨_,⟨m,body,rfl⟩,rfl⟩
        exact ⟨m,body,rfl⟩
      · rintro ⟨m,body,rfl⟩
        exact ⟨_,⟨m,body,rfl⟩,rfl⟩)

/-- The current activation and the nearest ScriptOrModule of its
predecessors suffice for the standard identity queries. -/
structure State where
  running : ExecutionContext
  inherited : Option ScriptOrModule

def State.replace (s : State) (next : ExecutionContext) : State :=
  ⟨next,s.running.origin.or s.inherited⟩

def State.active (s : State) := s.running.origin.or s.inherited

theorem compact (c : ExecutionContext) (rest xs : ContextStack) :
    let s := xs.foldl State.replace ⟨c,getActiveScriptOrModule rest⟩
    (logical c rest xs).head? = some s.running ∧
    getActiveScriptOrModule (logical c rest xs) = s.active := by
  induction xs generalizing c rest with
  | nil =>
    simp only [logical,List.foldl_nil,List.head?_cons,State.active,true_and]
    cases eq : c.origin <;> simp [getActiveScriptOrModule,List.findSome?,eq]
  | cons x xs ih =>
    have prev : getActiveScriptOrModule ((identity c).logical :: rest) =
        c.origin.or (getActiveScriptOrModule rest) := by
      cases eq : c.origin <;> simp [getActiveScriptOrModule,List.findSome?,identity,
        Identity.logical,eq]
    have step := ih x ((identity c).logical :: rest)
    rw [prev] at step
    exact step

end Ecma262.Runtime.Tail.Resources
