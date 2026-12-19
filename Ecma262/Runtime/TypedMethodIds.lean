module

public import Ecma262.Runtime.BinaryTypes

@[expose] public section

namespace Ecma262.Runtime

inductive TypedMethod where
  | fromSource | ofItems
  | buffer | byteLength | byteOffset | length | tag
  | getAt | copyWithin | entries | every | fill | filter | find | findIndex | findLast
  | findLastIndex | forEach | includes | indexOf | join | keys | lastIndexOf | map
  | reduce | reduceRight | reverse | set | slice | some | subarray | toLocaleString
  | toReversed | values | replaceAt
  deriving DecidableEq, Repr

end Ecma262.Runtime
