module

public import Ecma262.Runtime.FunctionCreate
public import Ecma262.Runtime.Iterator

@[expose] public section

namespace Ecma262.Runtime

/-- The internal adder captures its result object at creation. -/
def fromEntriesAdder (r : Realm) (target : ObjectId) (k v : Value) : Program Value := do
  let name ← propertyKey r k
  createDataPropertyOrThrow target name v
  return .undefined

def fromEntries (r : Realm) (items : Value) : Program Value := do
  Program.fromResult items.requireObjectCoercible
  let obj ← ordinaryObjectCreate (some r.objectProto)
  let adder ← createBuiltinFunction r (.fromEntriesAdder obj) 2 (.str JSString.empty)
  addEntriesFromIterable r obj items (.object adder)

end Ecma262.Runtime
