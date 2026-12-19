import Checks.ScriptBranchRealm
import Checks.ScriptBranchCode
import Ecma262.Runtime.Tail.Resources.ScriptBranchReplay
import Ecma262.Runtime.Runner.Script

/-! A host-supplied BigInt parameter for the actual source
    "use strict";const F=x=>x?F(x-1n):x;F(x);
The lexical name x at the final call is global. The argument x in the
recursive call is the local parameter. The recursive site is in tail
position, while the outer call is not (see tail_positions). -/
namespace Checks.ScriptBranch
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open Runtime.Tail.Resources.ScriptBranch Runtime.RealmStages
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The specialization depends only on the realm, newly allocated script
identity and concrete source, never on a heap witness or a recursion bound. -/
def descriptor (r : Realm) (i : Nat) : FunctionSlots :=
  {sourceFlags := arrow.sourceFlags, sourceText := arrow.source, params := arrow.params,
   code := arrow.body, strict := arrow.strict, thisMode := .lexical, scope := r.globalEnv,
   privateEnv := none, origin := some (.script i), asynchronous := arrow.asynchronous,
   site := ⟨2*i,arrow.path⟩}

theorem descriptor_eq (h : Heap) (r : Realm) (i n : Nat) :
    state h r refined.val i n arrow = descriptor r i := rfl

/-- A separate program for this exact source with the script's final
expression evaluated by the compact loop. It parses the same text,
reads the resulting record and checks the same script translation. -/
def specialized (r : Realm) : Program (ParseResult Completion) := do
  match ← parseScript r (.points sourceText) with
  | .error errors => return .error errors
  | .ok i =>
    let recd ← Program.issue (.readScript i)
    let a := recd.realm
    match ScriptSyntax.translatedScript a {} {annexB := a.browser} recd.code with
    | .error gap => syntaxFailure gap
    | .ok _ => return .ok (← scriptEvaluation a i
        (withCall a arrow (compactCall a (descriptor a i))))

def launch (r : Realm) (n : Nat) (p : Program (ParseResult Completion)) := do
  initializeHostDefinedRealm r {legacyBuiltins := {},sharedAccess := .concurrent}
  supply r n
  p

variable {r : Realm} {δ : Dispatch} {h f : Heap} {i k n : Nat}

theorem paired (ex : Execution δ r sourceText refined.val arrow h i k n f) :
    Runs δ (given h r n) (Runner.script r (.points sourceText)) (Lexical.atStack f h.contexts)
      (.ok (.ok result)) ∧
    Runs δ (given h r n) (specialized r) (Lexical.atStack f h.contexts)
      (.ok (.ok result)) := by
  refine ⟨ex.parsed.bind_normal (ex.evaluated.bind_normal .done),?_⟩
  have recd : (start h r refined.val i n).scripts i = some ⟨r,refined.val,none⟩ := by
    simp [start,stored]
  unfold specialized
  refine ex.parsed.bind_normal (.step (.readScript recd) ?_)
  simp only
  exact ex.compact.bind_normal .done

/-- Both programs from the same empty heap, using actual ECMA dispatch
and the installed generator and global objects. This is a statement about
Runs, independent of the search bounds of the executable runner. -/
theorem countdown (p : RealmLayout.Policies) (off : p.browser = false) (n : Nat) :
    let r := RealmLayout.realm p
    ∃ a b k f, Bootstrapped r Runner.empty {} .concurrent a b ∧ b.heap.contexts.length = 1 ∧
      Execution (stageDispatch r) r sourceText refined.val arrow b.heap k k n f ∧
      Runs (stageDispatch r) Runner.empty (launch r n (Runner.script r (.points sourceText)))
        (Lexical.atStack f b.heap.contexts) (.ok (.ok (.normal (some (.bigint 0))))) ∧
      Runs (stageDispatch r) Runner.empty (launch r n (specialized r))
        (Lexical.atStack f b.heap.contexts) (.ok (.ok (.normal (some (.bigint 0))))) := by
  intro r
  obtain ⟨a,b,k,boot,length,openName,next,blank,room,fresh⟩ := bootstrap p off
  obtain ⟨f,ex⟩ := Runtime.Tail.Resources.ScriptBranch.run
    (host := {agentSignifier := r.agentSignifier}) (policy := some StableSort.policy)
    (code r off) blank fresh openName next room n
  obtain ⟨one,two⟩ := paired ex
  exact ⟨a,b,k,f,boot,length,ex,boot.run.bind_normal (ex.bound.bind_normal one),
    boot.run.bind_normal (ex.bound.bind_normal two)⟩

end Checks.ScriptBranch
