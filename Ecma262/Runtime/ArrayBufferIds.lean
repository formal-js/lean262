module

public import Ecma262.Runtime.BinaryTypes

@[expose] public section

namespace Ecma262.Runtime

inductive ArrayBufferMethod where
  | isView
  | byteLength (shared : Bool)
  | maxByteLength (shared : Bool)
  | detached | resizable | growable
  | resize | grow
  | slice (shared : Bool)
  | transfer | transferToFixedLength
  deriving DecidableEq, Repr

end Ecma262.Runtime
