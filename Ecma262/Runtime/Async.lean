module

public import Ecma262.Runtime.PromiseJobs
public import Ecma262.Runtime.DisposableStack
public import Ecma262.Runtime.AsyncIterator

@[expose] public section

namespace Ecma262.Runtime

def asyncBlockStart (ctx : ExecutionContext) (cap : PromiseCapability)
    (body : Statement) : Program Unit :=
  .startAsync ctx cap body .endWith

def asyncFunctionStart (cap : PromiseCapability) (body : Statement) : Program Unit := do
  let running ← required (← Program.issue .contexts).head?
  asyncBlockStart running cap body

def await (r : Realm) (arg : Value) : Program Value := do
  let promise ← promiseResolve r r.promiseConstructor arg
  let index ← Program.issue .reserveSuspension
  let yes ← createPromiseClosure r (.resume index false) 1
  let no ← createPromiseClosure r (.resume index true) 1
  let _ ← performPromiseThen r promise (.object yes) (.object no)
  Program.issue (.suspendAt index)

def resumeAwait (index : Nat) (reject : Bool) (v : Value) : Program Value := do
  let result := if reject then Except.error (Abrupt.thrown v) else .ok v
  Program.issue (.resumeAsync index result)
  return .undefined

def newIntrinsicCapability (r : Realm) := newPromiseCapability r (.object r.promiseConstructor)

def asyncDisposal (r : Realm) : AsyncDisposal :=
  ⟨newIntrinsicCapability,await r,asyncFunctionStart⟩

def asyncIterationOps (r : Realm) : AsyncIteration := asyncIteration r (await r)

end Ecma262.Runtime
