module

public import Ecma262.Runtime.ClassEarlyAudit.InitializersCompiler
public import Ecma262.Runtime.Runner.PendingAwait

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
The pinned grammar at spec.html:24919–24920 passes both Yield and Await
to the field initializer. The field's early errors at 24992–24999 test
ContainsArguments and SuperCall. The enclosing lexical environment is
captured by an ordinary function (25353–25367). DefineField calls that
function with the new receiver and no arguments (6594–6595, 13690–13705).

The suspension evidence below locates two draft boundaries.

* Yield uses GeneratorYield in the non-async branch (51888–51890).
  Here the current function has no Generator component (51849–51857).
  The .yielding command records the attempted transfer and the created
  iterator result. The assertions at 51871 and 51873 fail before the
  state update and transfer at 51874–51875.
* Await installs reactions and invokes RunCallerContext(~empty~)
  (52485–52506). The resumed caller receives a normal completion with
  ~empty~ (12193–12209). The ordinary [[Call]] interface at 13561–13586
  requires a language value or a throw. There is no conversion of ~empty~
  into undefined here. At the observed pause the scheduled reaction has
  no saved async continuation in this heap.

We prove the successful source computation, the constructor prefix,
the initializer's own pause, and absence of a direct normal return.
We make no claim of a completed construction or a draft-sanctioned
resumption of these particular initializers.
-/

namespace Ecma262.Runtime.ClassEarlyAudit.Initializers
open Runner
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def Kind.tag : Kind → Grammar.NT
  | .yield => .YieldExpression
  | .wait => .AwaitExpression

def Evidence (k : Kind) (last : Heap) (point : SuspensionPoint) : Prop :=
  match k,point with
  | .yield,.yielding (.object result) => ∃ cell v,
      last.objects result = some cell ∧
      cell.base.own (key "done") = some ⟨.data (.boolean false) true,true,true⟩ ∧
      cell.base.own (key "value") = some ⟨.data v true,true,true⟩
  | .wait,.awaitAt index => PendingAwait.Pending last index
  | _,_ => False

/-- Suspends has rules for suspension *within* a program and none
for propagating a suspension across a nested [[Call]] boundary. -/
theorem no_boundary_pause (δ : Dispatch) (h final : Heap) (fn recv : ObjectId)
    (point : SuspensionPoint) (resume : Outcome Value → Program Value) :
    ¬ Suspends δ h (invoke fn (.call (.object recv) [])) final point resume := by
  intro paused
  cases paused with
  | step _ rest => cases rest

/-- Run the actual source from an empty heap to obtain a class. Then
follow its [[Construct]] body through object creation to the initializer
call. The last suspension belongs to the initializer's [[Call]] body. -/
def Witness (p : RealmLayout.Policies) (text : SourceText) (kind : Kind) : Prop :=
  let r := RealmLayout.realm p
  let δ := dispatch r (isolatedHost p.agentSignifier p.agentCanSuspend)
  ∃ h ctor c field fn constructBody live recv next cell slots body last point resume ctx,
    Runs δ empty (do initializeHostDefinedRealm r {}; script r text)
      h (.ok (.ok (.normal (some (.object ctor))))) ∧
    Waiters.Verified δ.host.agentSignifier δ.host.agentCanSuspend h ∧
    h.objects ctor = some c ∧ c.constructor = true ∧
    c.flavor = .builtin .defaultClassConstructor ∧ c.constructorKind = .base ∧
    c.fields = [⟨field,some fn⟩] ∧
    δ.body h.contexts ctor c (.construct [] ctor) = some constructBody ∧
    BeforeCall δ live fn recv next h constructBody ∧ h.objects recv = none ∧
    (∃ obj, live.objects recv = some obj) ∧
    live.objects fn = some cell ∧ cell.callable = true ∧ cell.flavor = .function slots ∧
    slots.fieldInitializerName = some field ∧ slots.strict = true ∧
    slots.thisMode = .strict ∧ slots.asynchronous = false ∧ slots.classConstructor = false ∧
    slots.code.symbol = some .Initializer ∧ slots.code.contains kind.tag = true ∧
    δ.body live.contexts fn cell (.call (.object recv) []) = some body ∧
    Blocked body ∧
    (∀ final v, ¬ Runs δ live (invoke fn (.call (.object recv) [])) final (.ok v)) ∧
    Suspends δ live body last point resume ∧
    last.contexts.head? = some ctx ∧ ctx.function = some fn ∧ ctx.generator = none ∧
    last.generatorKind = none ∧ Evidence kind last point

structure Certificate (p : RealmLayout.Policies) (text : SourceText) (kind : Kind) : Type 1 where
  witnessed : Witness p text kind

private theorem nongenerator {h : Heap} {ctx : ExecutionContext}
    (top : h.contexts.head? = some ctx) (empty : ctx.generator = none) :
    h.generatorKind = none := by
  simp [Heap.generatorKind,top,empty]

private def provePoint (kind : Kind) (last : Heap) (point : SuspensionPoint) :
    Except String (PLift (Evidence kind last point)) := do
  match k : kind, p : point with
  | .yield,.yielding (.object result) =>
    match cell : last.objects result with
    | none => throw "yielded object missing"
    | some obj =>
      match value : obj.base.own (key "value") with
      | some ⟨.data v true,true,true⟩ =>
        if done : obj.base.own (key "done") = some ⟨.data (.boolean false) true,true,true⟩ then
          return ⟨by rw [k,p]; exact ⟨obj,v,cell,done,value⟩⟩
        else throw "missing done: false"
      | _ => throw "missing iterator value"
  | .wait,.awaitAt index =>
    let pending ← PendingAwait.inspect last index
    return ⟨by rw [k,p]; exact pending.down⟩
  | _,_ => throw "different pause"

def probe (p : RealmLayout.Policies) (text : SourceText) (kind : Kind)
    (parseFuel := 200000) (fuel := 20000) :
    Except String (Certificate p text kind) := do
  let initial := RealmLayout.realm p
  let host := isolatedHost p.agentSignifier p.agentCanSuspend
  let δ := dispatch initial host
  let handlers := frames initial host
  let ⟨h,out,s,cert⟩ ← runSource p text parseFuel fuel
  match result : out with
  | .ok (.ok (.normal (some (.object ctor)))) =>
    match found : h.objects ctor with
    | none => throw "missing constructor"
    | some c =>
      match flavor : c.flavor, fields : c.fields with
      | .builtin .defaultClassConstructor,[⟨field,some fn⟩] =>
        if ctorOk : c.constructor = true ∧ c.constructorKind = .base then
          match selected : δ.body h.contexts ctor c (.construct [] ctor) with
          | none => throw "missing [[Construct]]"
          | some constructBody => do
            let b ← seek δ handlers fn fuel s h constructBody
            match fresh : h.objects b.recv, allocated : b.live.objects b.recv,
                stored : b.live.objects fn with
            | none,some receiver,some cell =>
              match funSlot : cell.flavor with
              | .function slots =>
                if good : cell.callable = true ∧ slots.fieldInitializerName = some field ∧
                    slots.strict = true ∧ slots.thisMode = .strict ∧ slots.asynchronous = false ∧ slots.classConstructor = false ∧
                    slots.code.symbol = some .Initializer ∧ slots.code.contains kind.tag = true then
                  match invoke : δ.body b.live.contexts fn cell (.call (.object b.recv) []) with
                  | none => throw "missing initializer [[Call]]"
                  | some body => do
                    let some no := checkBlocked funSlot good.2.1 invoke kind fuel
                      | throw "could not establish absence of direct normal return"
                    match ← Inspect.read δ handlers fuel b.supply b.live body with
                    | .done .. => throw "initializer completed without suspension"
                    | .pause last _ point resume paused =>
                      match top : last.contexts.head? with
                      | none => throw "missing current execution context"
                      | some ctx =>
                        if frame : ctx.function = some fn ∧ ctx.generator = none then
                          match provePoint kind last point with
                          | .error e => throw e
                          | .ok checked =>
                            return ⟨by
                              obtain ⟨callable,key,strict,mode,async,ordinary,code,tag⟩ := good
                              exact ⟨h,ctor,c,field,fn,constructBody,b.live,b.recv,b.next,cell,slots,
                                body,last,point,resume,ctx,result ▸ cert.1,cert.2,found,ctorOk.1,flavor,
                                ctorOk.2,fields,selected,b.prefixProof,fresh,⟨receiver,allocated⟩,
                                stored,callable,funSlot,key,strict,mode,async,ordinary,code,tag,invoke,
                                no.down,(fun _ v => no_normal_invocation stored invoke no.down v),
                                paused,top,frame.1,frame.2,nongenerator top frame.2,checked.down⟩⟩
                        else throw "unexpected function or generator context"
                else throw "unexpected initializer slots"
              | _ => throw "initializer is not a function"
            | _,_,_ => throw "receiver was not freshly allocated or initializer missing"
        else throw "not a base constructor"
      | _,_ => throw "expected a single initialized field on a default constructor"
  | _ => throw "expected source to return a class"

end Ecma262.Runtime.ClassEarlyAudit.Initializers
