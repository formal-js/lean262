import Checks.TailBranchScript
import Ecma262.Runtime.RealmStages.Allocation

namespace Checks.TailBranch
open Ecma262 Grammar Runtime Runtime.Tail.Resources
open EnvironmentRecords (store at_store)
open Branch (Next Linked keyF pending cycle count)
open Lexical (Room)
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {h : Heap} {r : Realm} {ctx : ExecutionContext} {id : EnvId} {k : Nat}
  {host : Host} {policy : Option Sort.Policy}
local notation "machine" => ecmaDispatch ctx.realm {} host policy

def prepared (h : Heap) (id : EnvId) := store h id (.declarative pending)
def installation (h : Heap) (ctx : ExecutionContext) (id : EnvId) (fn : ObjectId) :=
  let m := ArrowAudit.installed (prepared h id) ctx id recursive fn keyF
  store m id (.declarative (cycle fn))
def slots (h : Heap) (ctx : ExecutionContext) (id : EnvId) :=
  ArrowAudit.closure (prepared h id) ctx id recursive

/-- Instantiate the strict-mode const declaration. The name is reserved
before the initializer is evaluated. NamedEvaluation closes over that
still-uninitialized binding, which is then initialized to the arrow. -/
theorem declare (top : h.contexts.head? = some ctx) (lex : ctx.lexical = some id)
    (blank : h.envs id = some (.declarative (.create none)))
    (next : Next ctx.realm h) (room : Room h k) :
    Runs machine h (createBinding id keyF (.immutableBinding true)) (prepared h id) (.ok ()) ∧
    Runs machine (prepared h id) (statement.run ctx.realm)
      (installation h ctx id ⟨k⟩) (.ok (.normal none)) ∧
    Linked (installation h ctx id ⟨k⟩) ctx.realm ⟨k⟩ (slots h ctx id) ∧
    Room (installation h ctx id ⟨k⟩) (k+1) := by
  let start := prepared h id
  let fn := ObjectId.mk k
  let m := ArrowAudit.installed start ctx id recursive fn keyF
  have reserved : Runs machine h (createBinding id keyF (.immutableBinding true)) start (.ok ()) :=
    (EnvironmentRecords.Container.create_iff (c := .plain) (d := .create none)
      (h := h) blank trivial rfl).mpr ⟨rfl,rfl⟩
  have resolve : Runs machine start (resolveBinding keyF true) start
      (.ok ⟨.binding id keyF,true⟩) :=
    EnvironmentRecords.resolve_iff.mpr ⟨ctx,id,top,lex,
      .found (e := .declarative pending) at_store .done⟩
  have arrow : Runs machine start (AssignmentRhs.evaluate ctx.realm (some keyF)
      ((ScriptSyntax.arrowExpression recursive).rhs ctx.realm)) m (.ok (.object fn)) :=
    (ArrowAudit.inference recursive ctx.realm keyF).mpr
      ⟨fn,⟨ctx,id,keyF,top,lex,(room k (Nat.le_refl _)).2.1,rfl,rfl⟩,rfl⟩
  have stored : Runs machine m (initializeBinding id keyF (.object fn))
      (installation h ctx id fn) (.ok ()) :=
    (EnvironmentRecords.Container.initialize_iff (c := .plain) (d := pending)
      (k := .immutableBinding true) (h := m) (i := id) (n := keyF) (v := .object fn)
      at_store trivial rfl).mpr ⟨rfl,rfl⟩
  refine ⟨reserved,?_,?_,?_⟩
  · simp only [statement,ScriptBody.run,IR.Stmt.denote,IR.Dispose.denoteOpt,IR.Binding.denoteAll,
      IR.Binding.denote,lexicalDeclaration,bindingEvaluation,items,List.forIn_cons,
      List.forIn_nil,Bind.bind,Program.bind_assoc]
    exact resolve.bind_normal (arrow.bind_normal (stored.bind_normal .done))
  · have ne := next.other (g := ⟨k⟩) ((room k (Nat.le_refl _)).2.1)
    refine ⟨next.preserves ?_,⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,at_store⟩
    simp only [installation,ArrowAudit.installed,FunctionDefinitionAudit.created,
      prepared,store,Heap.get_other _ _ _ _ ne]
  · intro i high
    obtain ⟨env,obj,gen⟩ := room i (by omega)
    have diff : i ≠ k := by omega
    have other : (⟨i⟩ : EnvId) ≠ id := by intro eq;rw [eq,blank] at env;contradiction
    simp only [Lexical.Fresh,installation,ArrowAudit.installed,FunctionDefinitionAudit.created,
      prepared,store,Heap.set,ObjectId.mk.injEq,other,diff,ite_false,env,obj,gen,and_self]


/-- Sites in a block get the immutable binding through the actual
BlockDeclarationInstantiation driven by the compiler's declaration list. -/
theorem block (top : h.contexts.head? = some ctx)
    (reserve : Runs machine h (createBinding id keyF (.immutableBinding true))
      (prepared h id) (.ok ())) :
    Runs machine h (blockDeclarationInstantiation id ((statement.blockScope.getD []).map IR.BlockDecl.denote)
      ctx.realm.browser) (prepared h id) (.ok ()) := by
  simp only [statement,Option.getD,List.map_cons,List.map_nil,IR.BlockDecl.denote,
    blockDeclarationInstantiation,Bind.bind,List.forIn_cons,List.forIn_nil,Program.bind_assoc]
  refine EnvironmentRecords.context_iff.mpr ⟨ctx,top,?_⟩
  simp only [↓reduceIte,Program.bind_assoc]
  exact reserve.bind_normal .done

/-- Minimal test fixture. A fresh block scope is supplied by the harness.
The generator next function is installed using the same instruction as
the synchronous generator initialization in CreateIntrinsics. -/
def caller (r : Realm) : ExecutionContext :=
  {realm := r,lexical := some ⟨0⟩,variableEnv := some ⟨0⟩}

def seed (r : Realm) (xs : ContextStack) : Heap :=
  {objects := fun _ => none,envs := fun i => if i = ⟨0⟩ then some (.declarative (.create none)) else none,
   contexts := caller r :: xs}

def intrinsic (r : Realm) (xs : ContextStack) : Heap :=
  StandardObjects.initialized (seed r xs) r r.generatorNext (.generatorMethod false .next)
    r.functionProto 1 (lit "next") (lit "next")

def installNext (r : Realm) :=
  installFunction r r.generatorNext (.generatorMethod false .next) r.functionProto 1 (lit "next")

theorem fixture (r : Realm) (xs : ContextStack) :
    Runs (RealmStages.stageDispatch r) (seed r xs) (installNext r) (intrinsic r xs) (.ok ()) ∧
    Next r (intrinsic r xs) ∧ Room (intrinsic r xs) (r.generatorNext.id+1) := by
  refine ⟨RealmStages.named_function _ _ _ _ _ _ _ rfl,⟨_,Heap.get_set ..,rfl,rfl,rfl⟩,?_⟩
  intro j high
  have ng : (⟨j⟩ : ObjectId) ≠ r.generatorNext := by
    intro eq
    have eq' : j = r.generatorNext.id := congrArg ObjectId.id eq
    omega
  have nz : j ≠ 0 := by omega
  simp only [intrinsic,StandardObjects.initialized,Lexical.Fresh,Heap.set,ng,
    seed,EnvId.mk.injEq,nz,ite_false,and_self]


/-- The external caller supplies a BigInt. Its call is outside tail
position, so its own context remains live until the recursion returns. -/
def application (r : Realm) (n : Nat) : Program Value :=
  evalValue r (CallAudit.evaluate r true false Branch.readF
    (argumentListEvaluation r [.single (.done (.value (count n)))]))

theorem applyF {δ : Dispatch} {s : FunctionSlots} {fn : ObjectId} {n : Nat} {f : Heap}
    (link : Linked h ctx.realm fn s) (top : h.contexts.head? = some ctx)
    (env : ctx.lexical = some s.scope)
    (run : Runs δ h (Branch.invokeAt fn n) f (.ok (count 0))) :
    Runs δ h (application ctx.realm n) f (.ok (count 0)) := by
  have resolve : Runs δ h (resolveBinding keyF true) h (.ok ⟨.binding s.scope keyF,true⟩) :=
    EnvironmentRecords.resolve_iff.mpr ⟨ctx,s.scope,top,env,.found link.recursive .done⟩
  have read : Runs δ h (getBindingValue s.scope keyF true) h (.ok (.object fn)) :=
    Conventions.repeat_iff.mpr (.stop (.step (.readEnv link.recursive) (.step .resolve .done)))
  have ref : Runs δ h Branch.readF h (.ok (Branch.reference s)) := resolve.bind_normal .done
  have pair : Runs δ h (readOperand ctx.realm (Branch.reference s)) h
      (.ok (.object fn,Branch.reference s)) := read.bind_normal .done
  have receiver : Runs δ h (callReceiver (Branch.reference s)) h (.ok .undefined) :=
    .step (.readEnv link.recursive) .done
  obtain ⟨c,live,_,_,yes⟩ := link.live
  have test : Runs δ h (isCallable (.object fn)) h (.ok true) := by
    rw [← yes]
    exact .step (.read live) .done
  have actual : Runs δ h (call (.object fn) .undefined [count n]) f (.ok (count 0)) := by
    simp only [call,Bind.bind,CollectionKeys.Methods.read_at live,yes,ite_true]
    exact run
  have nested : Runs δ h (evaluateCall (.object fn) (Branch.reference s)
      (argumentListEvaluation ctx.realm [.single (.done (.value (count n)))]) false)
      f (.ok (count 0)) := receiver.bind_normal (test.bind_normal actual)
  have value : Runs δ h (CallAudit.evaluate ctx.realm true false Branch.readF
      (argumentListEvaluation ctx.realm [.single (.done (.value (count n)))]))
      f (.ok (.value (count 0))) :=
    ref.bind_normal (pair.bind_normal (nested.bind_normal .done))
  exact value.bind_normal .done

def setup (r : Realm) (continuation : Program Value) : Program Value := do
  installNext r
  blockDeclarationInstantiation ⟨0⟩ ((statement.blockScope.getD []).map IR.BlockDecl.denote) r.browser
  let .normal _ ← (statement.run r) | required none
  continuation

def address (r : Realm) : ObjectId := ⟨r.generatorNext.id+1⟩
def main (r : Realm) (xs : ContextStack) :=
  installation (intrinsic r xs) (caller r) ⟨0⟩ (address r)
def definition (r : Realm) (xs : ContextStack) :=
  slots (intrinsic r xs) (caller r) ⟨0⟩

def checkedSource : Source :=
  "\"use strict\";const F=x=>x?F(x-1n):x;".toList.map fun c =>
    ⟨c.val.toNat,by have := c.valid; omega⟩

/-- The parsed declaration and dynamically resolved call yield a paired
execution at every nonnegative BigInt. Both return 0n with *identical*
final heaps, including the inherited stack. Walk.each and Walk.parameters
apply at every activation, including the base case. -/
theorem countdown (r : Realm) (xs : ContextStack) (n : Nat) :
    SourceCode.Accepted .script {} checkedSource Script.refined.val ∧
    Runtime.AnnexC.occurrence Script.refined.val Script.site = some tree.val ∧
    isStrict .script Script.refined.val Script.site = some true ∧
    Tail.isInTailPosition .script Script.refined.val (Script.site ++ Script.call) = true ∧
    ScriptSyntax.translateBody r {strict := true} {} tree.val = .ok (.body statement) ∧
    ∃ ids f,
      Branch.Walk (RealmStages.stageDispatch r) r (address r) (definition r xs) (main r xs) n ids f ∧
      ids.length = n+1 ∧ ids.Nodup ∧
      Runs (RealmStages.stageDispatch r) (seed r xs) (setup r (application r n))
        (Lexical.atStack f (caller r :: xs)) (.ok (count 0)) ∧
      Runs (RealmStages.stageDispatch r) (seed r xs)
        (setup r (Branch.execute r (definition r xs) (address r) (count n)))
        (Lexical.atStack f (caller r :: xs)) (.ok (count 0)) := by
  let host : Host := {agentSignifier := r.agentSignifier}
  obtain ⟨install,next,room⟩ := fixture r xs
  obtain ⟨reserve,stmt,link,space⟩ := declare (ctx := caller r) (id := ⟨0⟩) (host := host)
    (policy := some StableSort.policy) (h := intrinsic r xs) rfl rfl rfl next room
  have instantiate := block rfl reserve
  obtain ⟨ids,f,path,length,distinct,ordinary,loop⟩ := Branch.paired (initial := r)
    (host := host) (policy := some StableSort.policy)
    (recursion r (prepared (intrinsic r xs) ⟨0⟩) (caller r) ⟨0⟩) link space n
  have invoked := applyF (ctx := caller r) link rfl rfl ordinary
  obtain ⟨position,strict,tail,_⟩ := Script.position
  exact ⟨Script.accepted,position,strict,tail,translation _,ids,f,path,length,distinct,
    install.bind_normal (instantiate.bind_normal (stmt.bind_normal invoked)),
    install.bind_normal (instantiate.bind_normal (stmt.bind_normal loop))⟩

end Checks.TailBranch
