module

public import Ecma262.Runtime.IteratorRecord

@[expose] public section

namespace Ecma262.Runtime

structure PromiseCapability where
  promise : ObjectId
  resolve : ObjectId
  reject : ObjectId

structure JobCallback where
  callback : ObjectId
  hostDefined : Option Nat := none

structure PromiseReaction where
  capability : Option PromiseCapability
  reject : Bool
  handler : Option JobCallback

inductive PromiseState where
  | pending (fulfill reject : List PromiseReaction)
  | fulfilled (value : Value)
  | rejected (reason : Value)

structure PromiseSlots where
  state : PromiseState := .pending [] []
  handled : Bool := false

inductive PromiseJob where
  | reaction (reaction : PromiseReaction) (arg : Value)
  | thenable (promise thenable : ObjectId) (callback : JobCallback)

/-- Addresses for specification records shared by built-in closures. -/
structure RecordId where
  index : Nat
  deriving DecidableEq

inductive PromiseRecord where
  | once (promise : Option ObjectId)
  | executor (resolve reject : Value)
  | results (values : List Value) (remaining : Nat)
  | called (flag : Bool)

inductive PromiseMethod where
  | reject | resolve | tryCall | withResolvers | catchError | finallyDo | thenDo
  deriving DecidableEq

inductive Combinator where
  | all | allSettled | any | race
  deriving DecidableEq

inductive PromiseClosure where
  | resolve (record : RecordId) (reject : Bool)
  | executor (record : RecordId)
  | finallyDo (ctor fn : ObjectId) (reject : Bool)
  | thunk (v : Value) (reject : Bool)
  | element (kind : Combinator) (cap : PromiseCapability) (results called : RecordId)
      (index : Nat) (reject : Bool)
  | unwrap (done : Bool)
  | closeIterator (it : IteratorRecord)
  | resume (index : Nat) (reject : Bool)

inductive AsyncIteratorMethod where
  | identity | dispose | next | returnValue | throwValue
  deriving DecidableEq

end Ecma262.Runtime
