module

public import Ecma262.Runtime.Tail.Resources.EffectsNested
public import Ecma262.Runtime.Builtins

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Effects
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

structure Request where
  fn : Value
  recv : Value
  args : List Value

structure Target where
  fn : ObjectId
  recv : Value
  args : List Value

def Target.invoke (y : Target) := Runtime.invoke y.fn (.call y.recv y.args)

/-- Call's own IsCallable check belongs to dispatch, after the caller's
PrepareForTailCall. In particular the arguments may already have had effects. -/
def Request.select (x : Request) : Program Target := do
  let .object obj := x.fn | .raise .typeError
  unless (← read obj).callable do .raise .typeError
  return ⟨obj,x.recv,x.args⟩

theorem select_eq (x : Request) :
    Program.bind x.select Target.invoke = call x.fn x.recv x.args := by
  rcases x with ⟨fn,recv,args⟩
  cases fn <;> first | rfl | skip
  simp only [Request.select,call,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext c
  cases c.callable <;> rfl

def resume : Request ⊕ Value → Program Value
  | .inr v => .done v
  | .inl x => do prepareForTailCall; call x.fn x.recv x.args

def evaluate (fn : Value) (source : Operand) (args : Arguments) : Program (Request ⊕ Value) := do
  let recv ← callReceiver source
  let actual ← args
  unless ← isCallable fn do return ← .raise .typeError
  return .inl ⟨fn,recv,actual⟩

def forward (fn recv : Value) (args : Arguments) : Program (Request ⊕ Value) := do
  unless ← isCallable fn do return ← .raise .typeError
  return .inl ⟨fn,recv,← args⟩

/-- EvaluateCall evaluates arguments even when the callee is not callable. -/
theorem evaluate_eq (fn : Value) (source : Operand) (args : Arguments) :
    evaluateCall fn source args true = Program.bind (evaluate fn source args) resume := by
  simp only [evaluateCall,evaluate,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext recv
  apply congrArg (Program.bind _)
  funext actual
  apply congrArg (Program.bind _)
  funext ok
  cases ok <;> rfl

/-- All three forwarding built-ins check the target before producing
the argument list. These equalities include failures of the list producer. -/
theorem functionCall_eq (fn recv : Value) (args : List Value) :
    functionCall fn recv args = Program.bind (forward fn recv (.done args)) resume := by
  simp only [functionCall,forward,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext ok
  cases ok <;> rfl

theorem functionApply_eq (r : Realm) (fn recv array : Value) :
    functionApply r fn recv array = Program.bind (forward fn recv
      (if array = .undefined ∨ array = .null then pure []
       else createListFromArrayLike r array Program.done)) resume := by
  simp only [functionApply,forward,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext ok
  cases ok
  · rfl
  · simp only [ite_true,Program.bind_assoc]
    split
    · rfl
    apply congrArg (Program.bind _)
    funext xs
    rfl

theorem reflectApply_eq (r : Realm) (fn recv array : Value) :
    Reflect.apply r fn recv array = Program.bind (forward fn recv
      (createListFromArrayLike r array Program.done)) resume := by
  simp only [Reflect.apply,forward,Bind.bind,Program.bind_assoc]
  apply congrArg (Program.bind _)
  funext ok
  cases ok
  · rfl
  · simp only [ite_true,Program.bind_assoc]
    apply congrArg (Program.bind _)
    funext xs
    rfl

def calls (frame : Target → ExecutionContext) (body : Target → Program (Request ⊕ Value)) :
    Family Target Request Value := ⟨frame,body,Request.select⟩

/-- With real [[Call]] as the next operation, the layer is literally
the source program inside its activation, without a stack hypothesis. -/
theorem layer_eq (frame : Target → ExecutionContext) (body : Target → Program (Request ⊕ Value))
    (x : Target) : (calls frame body).layer x Target.invoke =
        withContext (frame x) (Program.bind (body x) resume) := by
  simp only [Family.layer,Family.stage,calls,Program.bind_assoc]
  apply congrArg (withContext _)
  apply congrArg (Program.bind _)
  funext result
  cases result with
  | inr => rfl
  | inl req =>
    simp only [Family.dispatch,resume,Bind.bind,Program.bind_assoc]
    apply congrArg (Program.bind prepareForTailCall)
    funext _
    exact select_eq req

theorem stable_select (req : Request) : Stable req.select := by
  rcases req with ⟨fn,recv,args⟩
  cases fn <;> first | exact Stable.finish (.error (.fault .typeError)) | skip
  rename_i o
  apply Stable.bind (Stable.readObject o)
  intro c
  cases c.callable
  · exact Stable.finish (.error (.fault .typeError))
  · exact Stable.done _

theorem stable_callable (fn : Value) : Stable (isCallable fn) := by
  cases fn <;> first | exact Stable.done false | skip
  rename_i o
  exact Stable.bind (Stable.readObject o) (fun _ => .done _)

theorem stable_receiver (src : Operand) : Stable (callReceiver src) := by
  rcases src with v|⟨kind,strict⟩
  · exact Stable.done _
  cases kind with
  | unresolved => exact Stable.assertion none
  | property => exact Stable.done _
  | binding env _ => exact Stable.bind (Stable.readRecord env) (fun _ => .done _)

theorem stable_evaluate (fn : Value) (source : Operand) {args : Arguments} (items : Stable args) :
    Stable (evaluate fn source args) := by
  apply Stable.bind (stable_receiver source)
  intro _
  apply Stable.bind items
  intro _
  apply Stable.bind (stable_callable fn)
  intro ok
  cases ok
  · exact Stable.finish (.error (.fault .typeError))
  · exact Stable.done _

theorem stable_forward (fn recv : Value) {args : Arguments} (items : Stable args) :
    Stable (forward fn recv args) := by
  apply Stable.bind (stable_callable fn)
  intro ok
  cases ok
  · exact Stable.finish (.error (.fault .typeError))
  · exact Stable.bind items (fun _ => .done _)

theorem calls_compatible (frame : Target → ExecutionContext)
    {body : Target → Program (Request ⊕ Value)} (ok : ∀ x, Stable (body x)) :
    (calls frame body).Compatible :=
  Family.compatible _ ok stable_select

end Ecma262.Runtime.Tail.Resources.Effects
