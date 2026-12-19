module

public import Ecma262.Runtime.Tail.Resources.ScriptBranchEvaluation
public import Ecma262.Runtime.Tail.Resources.ScriptBranchBounds
public import Ecma262.Runtime.Tail.Resources.ScriptBranchFresh

@[expose] public section

/-! Full ScriptEvaluation and a constant-depth execution of the same
countdown. The input is a fresh host-provided global lexical binding.
No assumptions on the number of recursive calls or host sorting policy. -/
namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Grammar
open Branch (Next count)
open Lexical (Room atStack)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {t : OrdinaryFunctionSyntax} {src : Source} {tree : Node}
  {h f : Heap} {n k i : Nat} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
local notation "machine" => ecmaDispatch r {} host policy

def start (h : Heap) (r : Realm) (tree : Node) (i n : Nat) :=
  stored (given h r n) r tree i

def state (h : Heap) (r : Realm) (tree : Node) (i n : Nat) (t : OrdinaryFunctionSyntax) :=
  slots (start h r tree i n) r i n t

def root (h : Heap) (r : Realm) (tree : Node) (i n : Nat) (t : OrdinaryFunctionSyntax) (k : Nat) :=
  closed (start h r tree i n) r i n t ⟨k⟩

theorem roomAfter (blank : h.envs r.globalEnv = some (.global (emptyGlobal r))) (room : Room h k) :
    Room (start h r tree i n) k := by
  intro j high
  obtain ⟨env,obj,gen⟩ := room j high
  have ne : (⟨j⟩ : EnvId) ≠ r.globalEnv := by
    intro e
    rw [e,blank] at env
    contradiction
  exact ⟨(EnvironmentRecords.elsewhere ne).trans ((EnvironmentRecords.elsewhere ne).trans env),obj,gen⟩

/-- Both derivations finish at the same heap, restoring the original context
stack. The ordinary one evaluates the stored script. The second specializes
the outer call to a loop over the very same function's activated bodies. -/
structure Execution (δ : Dispatch) (r : Realm) (src : Source) (tree : Node)
    (t : OrdinaryFunctionSyntax) (h : Heap) (i k n : Nat) (f : Heap) : Prop where
  source : SourceProgram r src tree t
  bound : Runs δ h (supply r n) (given h r n) (.ok ())
  parsed : Runs δ (given h r n) (parseScript r (.points src)) (start h r tree i n) (.ok (.ok i))
  evaluated : Runs δ (start h r tree i n) (evaluateScriptRecord i) (atStack f h.contexts) (.ok result)
  actual : Runs δ (start h r tree i n) (scriptEvaluation r i ((program t).denote r))
    (atStack f h.contexts) (.ok result)
  compact : Runs δ (start h r tree i n)
    (scriptEvaluation r i (withCall r t (compactCall r (state h r tree i n t))))
    (atStack f h.contexts) (.ok result)
  path : Path δ r (state h r tree i n t) ⟨k⟩ i n (root h r tree i n t k) (k+1) n f

theorem run (code : SourceProgram r src tree t)
    (blank : h.envs r.globalEnv = some (.global (emptyGlobal r))) (free : h.scripts i = none)
    (openName : OpenName r h) (next : Next r h) (room : Room h k) (n : Nat) :
    ∃ f, Execution machine r src tree t h i k n f := by
  let a := start h r tree i n
  have live : a.envs r.globalEnv = some (.global (givenX r n)) := EnvironmentRecords.at_store
  have space : Room a k := roomAfter blank room
  obtain ⟨link,left⟩ := closure (next.preserves (f := a) rfl) live space t i
  have compiled := code.call i (reserved a r i n)
  obtain ⟨f,path⟩ := make (host := host) (policy := policy) compiled link left n
  have vis : OpenName r a := openName
  obtain ⟨one,two⟩ := evaluate_both vis live ((room k (Nat.le_refl _)).2.1) path compiled
  have record := code.record (h := given h r n) (i := i) one
  exact ⟨f,code,supply_run blank n,code.parse (h := given h r n) (i := i) free,record,one,two,path⟩

theorem Execution.retained (ex : Execution δ r src tree t h i k n f) :
    let out := atStack f h.contexts
    out.contexts = h.contexts ∧ out.scripts i = some ⟨r,tree,none⟩ ∧
    Global out r (state h r tree i n t) ⟨k⟩ i n ∧
    ∀ j, j ≤ n → out.envs ⟨k+1+2*j⟩ =
      some (.function (Branch.filled ⟨k⟩ (state h r tree i n t) (count (n-j)))) := by
  refine ⟨rfl,?_,ex.path.last.stack _,ex.path.parameters⟩
  change f.scripts i = _
  rw [ex.path.scripts]
  change (start h r tree i n).scripts i = _
  simp [start,stored]

/-- Every parameter setup, including the one for zero, has the same depth
at the method entry, generator yield, body and release checkpoints. -/
theorem Execution.bounded (ex : Execution machine r src tree t h i k n f)
    (j : Nat) (bound : j ≤ n) :
    ∃ a, Activation machine a r (state h r tree i n t) ⟨k⟩ (k+1+2*j) (n-j) i ∧
      Path machine r (state h r tree i n t) ⟨k⟩ i n a (k+1+2*j) (n-j) f := by
  have top : AtScript (root h r tree i n t k) i := ⟨scriptContext r i,h.contexts,rfl,rfl⟩
  obtain ⟨a,act,rest,_⟩ := ex.path.each top j bound
  exact ⟨a,act,rest⟩

end Ecma262.Runtime.Tail.Resources.ScriptBranch
