module

public import Ecma262.Runtime.Keyed
public import Ecma262.Runtime.MathMethodIds
public import Ecma262.Bytes

@[expose] public section

namespace Ecma262.Runtime

def mathConstants : List (JSString × Number) :=
  [(lit "E",Math.constant .e),
   (lit "LN10",Math.constant .ln10),
   (lit "LN2",Math.constant .ln2),
   (lit "LOG10E",Math.constant .log10e),
   (lit "LOG2E",Math.constant .log2e),
   (lit "PI",Math.constant .pi),
   (lit "SQRT1_2",Math.constant .sqrt1_2),
   (lit "SQRT2",Math.constant .sqrt2)]

def mathMethodsBeforeRandom : List (JSString × Nat × MathMethod) :=
  [(lit "abs",1,.abs),
   (lit "acos",1,.unary .acos),
   (lit "acosh",1,.unary .acosh),
   (lit "asin",1,.unary .asin),
   (lit "asinh",1,.unary .asinh),
   (lit "atan",1,.unary .atan),
   (lit "atanh",1,.unary .atanh),
   (lit "atan2",2,.atan2),
   (lit "cbrt",1,.unary .cbrt),
   (lit "ceil",1,.ceil),
   (lit "clz32",1,.clz32),
   (lit "cos",1,.unary .cos),
   (lit "cosh",1,.unary .cosh),
   (lit "exp",1,.unary .exp),
   (lit "expm1",1,.unary .expm1),
   (lit "floor",1,.floor),
   (lit "fround",1,.fround),
   (lit "f16round",1,.f16round),
   (lit "hypot",2,.hypot),
   (lit "imul",2,.imul),
   (lit "log",1,.unary .log),
   (lit "log1p",1,.unary .log1p),
   (lit "log10",1,.unary .log10),
   (lit "log2",1,.unary .log2),
   (lit "max",2,.max),
   (lit "min",2,.min),
   (lit "pow",2,.pow)]

def mathMethodsAfterRandom : List (JSString × Nat × MathMethod) :=
  [(lit "round",1,.round),
   (lit "sign",1,.sign),
   (lit "sin",1,.unary .sin),
   (lit "sinh",1,.unary .sinh),
   (lit "sqrt",1,.sqrt),
   (lit "sumPrecise",1,.sumPrecise),
   (lit "tan",1,.unary .tan),
   (lit "tanh",1,.unary .tanh),
   (lit "trunc",1,.trunc)]

def mathMethods : List (JSString × Nat × MathMethod) :=
  mathMethodsBeforeRandom ++ mathMethodsAfterRandom

def mathNumber (result : Eval Number) : Program Value := do
  return .number (← interpret result)

/-- Coerce every argument before testing the special values of variadic
functions. SumPrecise instead reads an iterable and requires Number values. -/
def mathMethod (r : Realm) (op : MathMethod) (args : List Value) : Program Value :=
  let cfg := r.options
  let x := argument args 0
  let y := argument args 1
  match op with
  | .abs => mathNumber (Math.abs cfg x)
  | .unary fn => do
    let n ← interpret (toNumber cfg x)
    return .number (r.mathPolicy.resolve (.unary fn n))
  | .atan2 => do
    let ny ← interpret (toNumber cfg x)
    let nx ← interpret (toNumber cfg y)
    return .number (r.mathPolicy.resolve (.atan2 ny nx))
  | .ceil => mathNumber (Math.ceil cfg x)
  | .clz32 => mathNumber (Math.clz32 cfg x)
  | .floor => mathNumber (Math.floor cfg x)
  | .fround => mathNumber (Buffer.fround cfg x)
  | .f16round => mathNumber (Buffer.f16round cfg x)
  | .hypot => do
    let coerced ← interpret (args.mapM (toNumber cfg))
    return .number (r.mathPolicy.resolve (.hypot coerced))
  | .imul => mathNumber (Math.imul cfg x y)
  | .max => mathNumber (Math.max cfg args)
  | .min => mathNumber (Math.min cfg args)
  | .pow => do
    match ← interpret (Math.pow cfg x y) with
    | .exact n => return .number n
    | .approximate base exponent => return .number (r.power base exponent)
  | .round => mathNumber (Math.round cfg x)
  | .sign => mathNumber (Math.sign cfg x)
  | .sqrt => mathNumber (Math.sqrt cfg x)
  | .sumPrecise => sumPrecise r x
  | .trunc => mathNumber (Math.trunc cfg x)

end Ecma262.Runtime
