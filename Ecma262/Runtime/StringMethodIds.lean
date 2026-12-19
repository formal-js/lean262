module

@[expose] public section

namespace Ecma262.Runtime

inductive StringStatic where
  | fromCharCode | fromCodePoint | raw
  deriving DecidableEq

def StringStatic.all : List StringStatic :=
  [.fromCharCode, .fromCodePoint, .raw]

def StringStatic.arity : StringStatic → Nat
  | _ => 1

theorem StringStatic.listed (op : StringStatic) : op ∈ StringStatic.all := by
  cases op <;> decide

inductive StringMethod where
  | «at» | charAt | charCodeAt | codePointAt | concat
  | endsWith | includes | indexOf | isWellFormed | lastIndexOf
  | padEnd | padStart | «repeat» | replace | replaceAll
  | slice | split | startsWith | substring | toString
  | toWellFormed | trim | trimEnd | trimStart | valueOf
  deriving DecidableEq

def StringMethod.all : List StringMethod :=
  [.«at», .charAt, .charCodeAt, .codePointAt, .concat,
   .endsWith, .includes, .indexOf, .isWellFormed, .lastIndexOf,
   .padEnd, .padStart, .«repeat», .replace, .replaceAll,
   .slice, .split, .startsWith, .substring, .toString,
   .toWellFormed, .trim, .trimEnd, .trimStart, .valueOf]

def StringMethod.arity : StringMethod → Nat
  | .isWellFormed | .toString | .toWellFormed | .trim | .trimEnd
  | .trimStart | .valueOf => 0
  | .replace | .replaceAll | .slice | .split | .substring => 2
  | _ => 1

theorem StringMethod.listed (op : StringMethod) : op ∈ StringMethod.all := by
  cases op <;> decide

end Ecma262.Runtime
