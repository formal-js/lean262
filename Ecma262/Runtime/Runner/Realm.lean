module

public import Ecma262.Runtime.StableSort
public import Ecma262.Runtime.Runner.CallFrames
public import Ecma262.Runtime.Laws
public import Ecma262.Runtime.Runner.Core
public import Ecma262.Runtime.RealmLayout
public import Ecma262.Runtime.FunctionExecution
public import Ecma262.Runtime.Intrinsics

@[expose] public section

namespace Ecma262.Runtime.Runner

def ecmaFrames (initial : Realm) (host : Host := {}) (opts : ScriptSyntax.Options := {})
    (sortPolicy : Option Sort.Policy := none) :
    Frames (ecmaDispatch initial opts host sortPolicy) where
  eval := fun r v strict => some ⟨_,rfl,evalFrame r v strict opts⟩
  method
  | stack, o, c, .call recv args =>
    match flavor : c.flavor, owner : c.realm with
    | .builtin code, some r =>
      some ⟨withContext {realm := r,function := some o}
        (exposeThrow r (builtinCall r o code recv args opts)),by
          simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,owner],.enter _ _⟩
    | .function slots, some r =>
      match checked : (compileFunction r slots opts).toOption with
      | none => none
      | some code =>
        some ⟨ordinaryCall r o slots code recv args,by
          simp [ecmaDispatch,flavor,functionBody,owner,checked],
          .bind (.localRun _) (fun _ => .enter _ _)⟩
    | _, _ => none
  | stack, o, c, .construct args nt =>
    match flavor : c.flavor, owner : c.realm with
    | .builtin code, some r =>
      if ctor : c.constructor = true then
        match op : builtinConstruct r o code args nt opts with
        | none => none
        | some p => some ⟨withContext {realm := r,function := some o} (exposeThrow r p),by
          simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ctor,owner,op],.enter _ _⟩
      else none
    | .function slots, some r =>
      if ctor : c.constructor = true then
        match checked : (compileFunction r slots opts).toOption with
        | none => none
        | some code =>
          let caller := (stack.head?.map ExecutionContext.realm).getD initial
          some ⟨ordinaryConstruct caller r o slots c.constructorKind code args nt,by
            simp [ecmaDispatch,flavor,functionBody,ctor,owner,checked]; rfl,
            constructFrame ..⟩
      else none
    | _, _ => none
  | _, _, _, _ => none

def initializeRealm (p : RealmLayout.Policies) (fuel : Nat) (hooks : RealmHooks := {}) :=
  let r := RealmLayout.realm p
  evaluateWith _ (ecmaFrames r {agentSignifier := p.agentSignifier} {} (some StableSort.policy)) fuel {} empty
    (initializeHostDefinedRealm r hooks)

/-- Continue an existing derivation. This permits reusing a realm snapshot
for independent searches without discarding the proof of initialization. -/
def follow {δ : Dispatch} {start : Heap} {first : Program α}
    (search : Search (Runs δ start first)) (fuel : Nat) (k : α → Program β)
    (frames : Frames δ := noFrames δ) :
    Search (Runs δ start (Program.bind first k)) := do
  let ⟨h,out,s,proof⟩ ← search
  match out, proof with
  | .error _, fail => return ⟨_,_,s,fail.bind_abrupt⟩
  | .ok x, ok =>
    let a ← evaluateWith δ frames fuel s h (k x)
    return ⟨a.heap,a.result,a.next,ok.bind_normal a.proof⟩

/-- Obtain the actual built-ins from the global object and use their
internal methods, including the caller/callee context transitions. -/
def roundTripJSON (r : Realm) (text : JSString) : Program Value := do
  let json ← get r.globalObject (key "JSON")
  let parse ← getV r json (key "parse")
  let v ← call parse json [.string text]
  let stringify ← getV r json (key "stringify")
  call stringify json [v]

def report {α : Type} {rel : Heap → Outcome α → Prop} : Search rel → Except String Nat
  | .ok ⟨_,.ok _,next,_⟩ => .ok next.object
  | .ok ⟨_,.error _,_,_⟩ => .error "abrupt completion"
  | .error reason => .error reason

theorem exists_of_success {rel : Heap → Outcome α → Prop}
    {search : Search rel} (ok : report search = .ok n) : ∃ h a, rel h (.ok a) := by
  cases search with
  | error => contradiction
  | ok answer =>
    obtain ⟨h,result,next,proof⟩ := answer
    cases result with
    | error => contradiction
    | ok a => exact ⟨h,a,proof⟩

end Ecma262.Runtime.Runner
