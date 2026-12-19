module

@[expose] public section

namespace Ecma262.Runtime

inductive ArrayMethod where
  | getAt | concat | copyWithin | every | fill | filter | find | findIndex | findLast
  | findLastIndex | flat | flatMap | forEach | includes | indexOf | join | lastIndexOf
  | map | pop | push | reduce | reduceRight | reverse | shift | slice | some
  | splice | toLocaleString | toReversed | toSpliced | unshift | replaceAt
  deriving DecidableEq

end Ecma262.Runtime
