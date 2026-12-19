module

public import Ecma262.Runtime.Runner.PendingAwait
public import Ecma262.Runtime.Runner.Inspect
public import Ecma262.Runtime.ArrayFromAsync.Continuation
public import Ecma262.Runtime.ArrowAudit.Call
public import Ecma262.Runtime.Runner.Frontend

@[expose] public section

namespace Ecma262.Runtime.ArrowAudit.Initializers
open SimpleAudit (before extend_suspension)
open ArrayFromAsync (pause_capture)

variable {δ : Dispatch} {r : Realm} {h allocated live final : Heap}
    {fn : ObjectId} {slots : FunctionSlots} {code : FunctionCode}
    {args : List Value} {ctx : ExecutionContext} {cap : PromiseCapability}
    {point : SuspensionPoint}

theorem capture_then {p : Program α} {next : Outcome Value → Program α}
    (pause : Suspends δ h p final point next) (k : Outcome α → Program β) :
    ∃ resume, Suspends δ h (Program.bind p.capture k) final point resume :=
  ⟨_,extend_suspension (pause_capture pause) k⟩

theorem enter {p : Program α} {next : Outcome Value → Program α}
    (pause : Suspends δ {h with contexts := ctx :: h.contexts} p final point next) :
    ∃ resume, Suspends δ h (withContext ctx p) final point resume := by
  unfold withContext
  exact ⟨_,.step .contexts (.step .replaceContexts (extend_suspension (pause_capture pause) _))⟩

/-- An initializer paused by Await has not yet run AsyncFunctionStart.
The handler for both normal and abrupt resumption is still pending. -/
theorem during {init : Program Unit} {next : Outcome Value → Program Unit}
    (pause : Suspends δ h init final point next) (body : Statement) :
    Suspends δ h (startAsyncBody r cap init body) final point
      (fun answer => startAsyncBody r cap (next answer) body) :=
  extend_suspension (pause_capture pause) _

theorem outer {next : Outcome Value → Program Unit}
    (created : Runs δ h (newIntrinsicCapability r) live (.ok cap))
    (pause : Suspends δ live (functionDeclarationInstantiation r fn slots code args)
      final point next) :
    ∃ resume, Suspends δ h (evaluateAsyncFunctionBody r fn slots code args) final point resume := by
  unfold evaluateAsyncFunctionBody
  exact ⟨_,before created (during pause _)⟩

/-- A lexical, non-constructor async arrow. This is a suspension of the
actual ordinary call, including its saved caller and exception handler. -/
theorem call_pauses {next : Outcome Value → Program Unit}
    (prepare : Runs δ h (prepareForOrdinaryCall r fn slots none) allocated (.ok ctx))
    (created : Runs δ {allocated with contexts := ctx :: allocated.contexts}
      (newIntrinsicCapability r) live (.ok cap))
    (pause : Suspends δ live (functionDeclarationInstantiation r fn slots code args)
      final point next)
    (arrow : slots.thisMode = .lexical) (constructor : slots.classConstructor = false)
    (ordinary : slots.fieldInitializerName = none)
    (body : slots.code.symbol = some .AsyncConciseBody) (mode : slots.asynchronous)
    (receiver : Value) :
    ∃ resume, Suspends δ h (ordinaryCall r fn slots code receiver args) final point resume := by
  obtain ⟨nextBody,stopped⟩ := outer created pause
  have eval : evaluateFunctionBody r fn slots code args =
      evaluateAsyncFunctionBody r fn slots code args := by
    unfold evaluateFunctionBody
    rw [ordinary,body,mode]; rfl
  unfold ordinaryCall
  simp only [constructor,arrow,Bool.false_eq_true,↓reduceIte,eval]
  have expose : ∃ resume, Suspends δ {allocated with contexts := ctx :: allocated.contexts}
      (exposeThrow r (evaluateAsyncFunctionBody r fn slots code args)) final point resume :=
    capture_then stopped _
  obtain ⟨_,st⟩ := expose
  obtain ⟨_,whole⟩ := enter (ctx := ctx) (h := allocated) st
  exact ⟨_,before prepare whole⟩


open Runner
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Source-level evidence for a suspension before the async computation
starts. This records the actual body selected by [[Call]] on the returned
object. A suspended call is not a completed invocation. -/
def Witness (p : RealmLayout.Policies) (text : SourceText) (arguments : List Value) : Prop :=
  let initial := RealmLayout.realm p
  let δ := dispatch initial (isolatedHost p.agentSignifier p.agentCanSuspend)
  ∃ h c fn op final index resume r slots code allocated ctx live cap next,
    Runs δ empty (do initializeHostDefinedRealm initial {}; script initial text)
      h (.ok (.ok (.normal (some (.object fn))))) ∧
    h.objects fn = some c ∧ δ.body h.contexts fn c (.call .undefined arguments) = some op ∧
    c.flavor = .function slots ∧ c.realm = some r ∧
    (compileFunction r slots {}).toOption = some code ∧
    slots.thisMode = .lexical ∧ slots.classConstructor = false ∧
    slots.fieldInitializerName = none ∧ slots.code.symbol = some .AsyncConciseBody ∧
    slots.asynchronous = true ∧
    Runs δ h (prepareForOrdinaryCall r fn slots none) allocated (.ok ctx) ∧
    Runs δ {allocated with contexts := ctx :: allocated.contexts}
      (newIntrinsicCapability r) live (.ok cap) ∧
    Suspends δ live (functionDeclarationInstantiation r fn slots code arguments)
      final (.awaitAt index) next ∧
    Suspends δ h op final (.awaitAt index) resume ∧ PendingAwait.Pending final index

structure Certificate (p : RealmLayout.Policies) (text : SourceText) (arguments : List Value) : Type 1 where
  witnessed : Witness p text arguments

def probe (p : RealmLayout.Policies) (text : SourceText) (arguments : List Value)
    (parseFuel := 200000) (fuel := 20000) :
    Except String (Certificate p text arguments) := do
  let initial := RealmLayout.realm p
  let host := isolatedHost p.agentSignifier p.agentCanSuspend
  let δ := dispatch initial host
  let read := frames initial host
  let run : Evaluate δ := evaluateWith δ read fuel
  let ⟨h,out,s,cert⟩ ← runSource p text parseFuel fuel
  match result : out with
  | .ok (.ok (.normal (some (.object fn)))) =>
    match found : h.objects fn with
    | none => throw "missing object"
    | some c =>
      match flavor : c.flavor, owner : c.realm with
      | .function slots, some r =>
        match compiled : (compileFunction r slots {}).toOption with
        | none => throw "translation failed"
        | some code => do
          if mode : slots.thisMode = .lexical ∧ slots.classConstructor = false ∧
              slots.fieldInitializerName = none ∧ slots.code.symbol = some .AsyncConciseBody ∧
              slots.asynchronous = true then
            let ⟨allocated,.ok ctx,s,prepare⟩ ← run s h (prepareForOrdinaryCall r fn slots none)
              | throw "failed call preparation"
            let entered := {allocated with contexts := ctx :: allocated.contexts}
            let ⟨live,.ok cap,s,create⟩ ← run s entered (newIntrinsicCapability r)
              | throw "failed promise capability creation"
            match ← Inspect.read δ read fuel s live
                (functionDeclarationInstantiation r fn slots code arguments) with
            | .done .. => throw "parameters completed without suspension"
            | .pause _ _ (.yielding _) _ _ => throw "unexpected yield"
            | .pause final _ (.awaitAt index) next paused =>
              let .ok pending := PendingAwait.inspect final index
                | throw "missing reaction or continuation already installed"
              return ⟨by
                obtain ⟨arrow,cls,field,body,async⟩ := mode
                obtain ⟨resume,proof⟩ := call_pauses prepare create paused arrow cls field body async .undefined
                refine ⟨h,c,fn,_,final,index,resume,r,slots,code,allocated,ctx,live,cap,next,
                  result ▸ cert.1,found,?_,flavor,owner,compiled,arrow,cls,field,body,async,
                  prepare,create,paused,proof,pending.down⟩
                simp [dispatch,ecmaDispatch,runtimeDispatch,flavor,owner,functionBody,compiled]⟩
          else throw "expected an async arrow"
      | _,_ => throw "ordinary function with realm required"
  | _ => throw "expected a returned object"

end Ecma262.Runtime.ArrowAudit.Initializers
