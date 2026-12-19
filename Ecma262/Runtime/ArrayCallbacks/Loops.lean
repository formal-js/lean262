module

public import Ecma262.Runtime.Flatten.Installation
public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.IndexProof

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

inductive Method
  | every | some | forEach | map | filter
  deriving DecidableEq

def Method.op : Method → ArrayMethod
  | .every => .every
  | .some => .some
  | .forEach => .forEach
  | .map => .map
  | .filter => .filter

def Method.label : Method → JSString
  | .every => lit "every"
  | .some => lit "some"
  | .forEach => lit "forEach"
  | .map => lit "map"
  | .filter => lit "filter"

/-- The two constructing methods retain their actual species result.
It is not presumed fresh, an Array, or distinct from the source. -/
inductive Mode
  | test (all : Bool)
  | each
  | map (target : ObjectId)
  | filter (target : ObjectId)

def Mode.finish : Mode → Value
  | .test all => .boolean all
  | .each => .undefined
  | .map target | .filter target => .object target

structure Visit where
  realm : Realm
  obj : ObjectId
  callback : Value
  thisArg : Value
  mode : Mode

open ArrayFn

/-- Rebase the actual range loops at an arbitrary source offset and, for
filter, at an arbitrary output cursor. The count is the unvisited suffix
of the original snapshot. -/
def loop (a : Visit) (i n next : Nat) : Program Value :=
  match a.mode with
  | .test all => do
    for j in List.range' i n do
      let k ← indexKey j
      if ← hasProperty a.obj k then
        let answer ← callbackAt a.callback a.thisArg a.obj j (← get a.obj k)
        if answer.toBoolean a.realm.options.web != all then return .boolean (!all)
    return .boolean all
  | .each => do
    for j in List.range' i n do
      let k ← indexKey j
      if ← hasProperty a.obj k then
        let _ ← callbackAt a.callback a.thisArg a.obj j (← get a.obj k)
    return .undefined
  | .map target => do
    for j in List.range' i n do
      let k ← indexKey j
      if ← hasProperty a.obj k then
        let mapped ← callbackAt a.callback a.thisArg a.obj j (← get a.obj k)
        createDataPropertyOrThrow target k mapped
    return .object target
  | .filter target => do
    let mut dest := next
    for j in List.range' i n do
      let k ← indexKey j
      if ← hasProperty a.obj k then
        let v ← get a.obj k
        let answer ← callbackAt a.callback a.thisArg a.obj j v
        if answer.toBoolean a.realm.options.web then
          createDataPropertyOrThrow target (← indexKey dest) v
          dest := dest + 1
    return .object target

def afterCall (a : Visit) (k : Key) (v answer : Value) (next : Nat)
    (rest : Nat → Program Value) : Program Value :=
  match a.mode with
  | .test all =>
    if answer.toBoolean a.realm.options.web != all then .done (.boolean (!all)) else rest next
  | .each => rest next
  | .map t => do
    createDataPropertyOrThrow t k answer
    rest next
  | .filter t => do
    if answer.toBoolean a.realm.options.web then
      createDataPropertyOrThrow t (← indexKey next) v
      rest (next+1)
    else rest next

def step (a : Visit) (i next : Nat) (rest : Nat → Program Value) : Program Value := do
  let k ← indexKey i
  if ← hasProperty a.obj k then
    let v ← get a.obj k
    let answer ← call a.callback a.thisArg [v,number i,.object a.obj]
    afterCall a k v answer next rest
  else rest next

theorem empty (a : Visit) (i next : Nat) : loop a i 0 next = .done a.mode.finish := by
  cases a with
  | mk r o cb arg m => cases m <;> rfl

theorem unroll (a : Visit) (i n next : Nat) :
    loop a i (n+1) next = step a i next (loop a (i+1) n) := by
  cases a with
  | mk r o cb arg m =>
    cases m <;>
      simp only [loop,step,List.range'_succ,List.forIn_cons,callbackAt,
        Bind.bind,Program.bind_assoc] <;>
      congr 1 <;> funext key <;> congr 1 <;> funext present <;> cases present
    all_goals first | rfl | skip
    all_goals
      simp only [↓reduceIte,Program.bind_assoc]
      congr 1 <;> funext value <;> congr 1 <;> funext answer
    all_goals
      cases a : answer.toBoolean r.options.web <;>
        simp only [afterCall,a,↓reduceIte,Program.bind_assoc] <;> first | rfl | (split <;> rfl)

end Ecma262.Runtime.ArrayCallbacks
