module

public import Ecma262.CollectionCost.GroupingProgram
public import Ecma262.Runtime.HostLayer.Exotic.Route
public import Ecma262.Runtime.LocaleFormat
public import Ecma262.Runtime.LocaleString
public import Ecma262.Runtime.SortDispatch
public import Ecma262.Runtime.AtomicWait
public import Ecma262.Runtime.Generator
public import Ecma262.Runtime.AsyncGenerator
public import Ecma262.Runtime.DynamicGenerator
public import Ecma262.Runtime.Modules
public import Ecma262.Runtime.ArrayAsync
public import Ecma262.Runtime.PromiseCombinators
public import Ecma262.Runtime.WeakProcessing
public import Ecma262.Runtime.IteratorEager
public import Ecma262.Runtime.IteratorHelper
public import Ecma262.Runtime.DisposableStack
public import Ecma262.Runtime.Atomics
public import Ecma262.Runtime.DataView
public import Ecma262.Runtime.TypedMethods
public import Ecma262.Runtime.Uint8
public import Ecma262.Runtime.DateParse
public import Ecma262.Runtime.Normalization
public import Ecma262.Runtime.Dynamic
public import Ecma262.Runtime.MathMethods
public import Ecma262.Runtime.CaseMapping
public import Ecma262.Runtime.Primitives
public import Ecma262.Runtime.JSONParse
public import Ecma262.Runtime.ParseGlobals
public import Ecma262.Runtime.ClosureIterators
public import Ecma262.Runtime.Array
public import Ecma262.Runtime.ArrayMethods
public import Ecma262.Runtime.StringMethods
public import Ecma262.Runtime.URI
public import Ecma262.Runtime.AnnexStrings
public import Ecma262.Runtime.DynamicImport
public import Ecma262.Runtime.JSONStringify
public import Ecma262.Runtime.Arguments
public import Ecma262.Runtime.Enumeration
public import Ecma262.Runtime.FromEntries

@[expose] public section

namespace Ecma262.Runtime

def isArrayBufferViewOutOfBounds (o : ObjectId) : Program Bool := do
  if (← read o).dataView.isSome then
    return (← makeDataViewWithBufferWitnessRecord o .sc).outOfBounds
  return (← makeTypedArrayWithBufferWitnessRecord o .sc).outOfBounds

def functionBind (target thisArg : Value) (args : List Value) : Program Value := do
  unless ← isCallable target do return ← .raise .typeError
  let obj ← requireObject target
  let bound ← boundFunctionCreate obj thisArg args
  let mut len := Number.zero
  if ← hasOwnProperty obj lengthKey then
    if let .number n ← get obj lengthKey then
      if n = .inf false then len := n
      else len := Number.ofInt (n.intForBits.toNat - args.length : Nat)
  setFunctionLength bound len
  let name ← get obj (key "name")
  let s := match name with | .string text => text | _ => JSString.empty
  setFunctionName bound (.inl (.str s)) (some (lit "bound"))
  return .object bound

def functionApply (r : Realm) (target recv array : Value) : Program Value := do
  unless ← isCallable target do return ← .raise .typeError
  let args ← if array = .undefined ∨ array = .null then pure []
             else createListFromArrayLike r array Program.done
  prepareForTailCall
  call target recv args

def functionCall (target recv : Value) (args : List Value) : Program Value := do
  unless ← isCallable target do return ← .raise .typeError
  prepareForTailCall
  call target recv args

def reflectMethod (r : Realm) (m : ReflectMethod) (args : List Value) : Program Value :=
  let a := argument args 0
  let b := argument args 1
  let c := argument args 2
  match m with
  | .apply => Reflect.apply r a b c
  | .construct => Reflect.construct r a b args[2]?
  | .defineProperty => Reflect.defineProperty r a b c
  | .deleteProperty => Reflect.deleteProperty r a b
  | .get => Reflect.get r a b args[2]?
  | .getOwnPropertyDescriptor => Reflect.getOwnPropertyDescriptor r a b
  | .getPrototypeOf => Reflect.getPrototypeOf a
  | .has => Reflect.has r a b
  | .isExtensible => Reflect.isExtensible a
  | .ownKeys => Reflect.ownKeys r a
  | .preventExtensions => Reflect.preventExtensions a
  | .set => Reflect.set r a b c args[3]?
  | .setPrototypeOf => Reflect.setPrototypeOf a b

def objectMethod (r : Realm) (m : ObjectMethod) (args : List Value) : Program Value :=
  let a := argument args 0
  let b := argument args 1
  match m with
  | .assign => ObjectFn.assign r a args.tail
  | .create => ObjectFn.create r a b
  | .defineProperties => ObjectFn.defineProperties r a b
  | .defineProperty => ObjectFn.defineProperty r a b (argument args 2)
  | .entries => ObjectFn.enumerate .pair r a
  | .freeze => ObjectFn.restrict .frozen a
  | .fromEntries => fromEntries r a
  | .getOwnPropertyDescriptor => ObjectFn.getOwnPropertyDescriptor r a b
  | .getOwnPropertyDescriptors => ObjectFn.getOwnPropertyDescriptors r a
  | .getOwnPropertyNames => ObjectFn.listKeys false r a
  | .getOwnPropertySymbols => ObjectFn.listKeys true r a
  | .getPrototypeOf => ObjectFn.getPrototypeOf r a
  | .groupBy => objectGroupBy r a b
  | .hasOwn => ObjectFn.hasOwn r a b
  | .is => return ObjectFn.same a b
  | .isExtensible => ObjectFn.extensible a
  | .isFrozen => ObjectFn.test .frozen a
  | .isSealed => ObjectFn.test .sealed a
  | .keys => ObjectFn.enumerate .key r a
  | .preventExtensions => ObjectFn.preventExtensions a
  | .seal => ObjectFn.restrict .sealed a
  | .setPrototypeOf => ObjectFn.setPrototypeOf a b
  | .values => ObjectFn.enumerate .value r a

def objectProtoMethod (r : Realm) (m : ObjectProtoMethod) (recv : Value)
    (args : List Value) : Program Value :=
  let a := argument args 0
  let b := argument args 1
  match m with
  | .hasOwnProperty => ObjectProto.hasOwn r recv a
  | .isPrototypeOf => ObjectProto.isPrototypeOf r recv a
  | .propertyIsEnumerable => ObjectProto.propertyIsEnumerable r recv a
  | .toLocaleString => ObjectProto.localeString r recv
  | .toString => ObjectProto.stringify r recv
  | .valueOf => ObjectProto.valueOf r recv
  | .getProto => ObjectFn.getPrototypeOf r recv
  | .setProto => ObjectProto.setProto recv a
  | .defineGetter => ObjectProto.legacyDefine r true recv a b
  | .defineSetter => ObjectProto.legacyDefine r false recv a b
  | .lookupGetter => ObjectProto.legacyLookup r true recv a
  | .lookupSetter => ObjectProto.legacyLookup r false recv a

def globalCall (r : Realm) (op : GlobalFunction) (args : List Value) : Program Value :=
  let a := argument args 0
  match op with
  | .parseInt => ParseGlobals.parseInt r a (argument args 1)
  | .parseFloat => ParseGlobals.parseFloat r a
  | .decodeURI => URI.decodeURI r a
  | .decodeURIComponent => URI.decodeURIComponent r a
  | .escape => legacyEscape r a
  | .unescape => legacyUnescape r a
  | .encodeURI => URI.encodeURI r a
  | .encodeURIComponent => URI.encodeURIComponent r a
  | .isFinite => do return .boolean (← interpret (globalIsFinite r.options a))
  | .isNaN => do return .boolean (← interpret (globalIsNaN r.options a))

def promiseClosure (r : Realm) (op : PromiseClosure) (args : List Value) : Program Value :=
  let a := argument args 0
  match op with
  | .resolve recId reject => promiseResolvingFunction r recId reject a
  | .executor recId => promiseCapabilityExecutor recId a (argument args 1)
  | .finallyDo ctor fn reject => promiseFinally r ctor fn reject a
  | .thunk v reject => promiseThunk v reject
  | .element kind cap results called index reject =>
    promiseElement r kind cap results called index reject a
  | .unwrap done => asyncUnwrap r done a
  | .closeIterator it => asyncCloseIterator r it a
  | .resume i reject => resumeReaction r i reject a

def builtinCall (r : Realm) (fn : ObjectId) (code : Builtin) (recv : Value)
    (args : List Value) (opts : ScriptSyntax.Options := {}) : Program Value :=
  let a := argument args 0
  let b := argument args 1
  match code with
  | .generatorFunctionCtor asyncMode => do return .object (← generatorFunctionConstructor r fn none asyncMode args opts)
  | .sort typed copy => sortBuiltin r typed copy recv a
  | .localeCompare => localeCompare r recv args
  | .localeLower => toLocaleLowerCase r recv args
  | .localeUpper => toLocaleUpperCase r recv args
  | .localeFormat op => localeFormatMethod r op recv args
  | .generatorMethod false method => generatorMethod r method recv a
  | .generatorMethod true method => asyncGeneratorMethod r method recv a
  | .generatorAwaitReturn g reject => generatorAwaitReturnReaction r g reject a
  | .defaultClassConstructor => do return .object (← defaultClassConstructor r fn none args)
  | .atomicWait false => atomicWait r args
  | .atomicWait true => atomicWaitAsync r args
  | .atomicNotify => atomicNotify r args
  | .importClosure op => dynamicImportClosure r (fun id => linkModule id opts)
      (fun realm id => evaluateModule realm id opts) op args
  | .moduleFulfilled m => moduleFulfilled r (fun id cap => executeModule id cap opts) m
  | .moduleRejected m => moduleRejected m a
  | .regExpCtor => do return .object (← regExpConstructor r fn none a b)
  | .regExpMethod op => regExpMethod r op recv a b
  | .stringPattern op => stringPattern r op recv a
  | .promiseCtor => do return .object (← promiseConstructor r none a)
  | .promiseMethod op => promiseMethod r op recv args
  | .promiseCombine kind => promiseCombine r kind recv a
  | .promiseClosure op => promiseClosure r op args
  | .asyncIterator op => asyncIterator r op recv args
  | .weakCtor kind => do return .object (← weakConstructor r kind none args)
  | .weak op => weakMethod r op recv args
  | .iteratorCtor => do return .object (← iteratorConstructor r none)
  | .iteratorEager op => iteratorEager r op recv args
  | .iteratorLazy op => iteratorLazy r op recv args
  | .iteratorZip keyed => Zip.start r keyed a b
  | .helperNext => iteratorHelper r recv false
  | .helperReturn => iteratorHelper r recv true
  | .disposableCtor mode => do return .object (← disposableConstructor r mode none)
  | .disposeAdopt callback v => disposeAdopt callback v
  | .disposeSyncAdapter callback => disposeSyncAdapter r newIntrinsicCapability callback recv
  | .disposable true .dispose => disposeAsyncCall r (asyncDisposal r) recv
  | .disposable mode op => disposableMethod r mode op recv args
  | .arrayBufferCtor shared => do return .object (← arrayBufferConstructor r shared none args)
  | .arrayBuffer op => arrayBufferMethod r op recv args
  | .typedArrayCtor e => do return .object (← typedArrayConstructor r e none args)
  | .typedMethod op => typedMethod r op recv args
  | .dataViewCtor => do return .object (← dataViewConstructor r none args)
  | .dataView op => dataViewMethod r op recv args
  | .uint8 op => uint8Method r op recv args
  | .atomics op => atomicMethod r op args
  | .globalFn op => globalCall r op args
  | .arrayCtor => do return .object (← arrayConstructor r fn none args)
  | .arrayFromAsync => asyncBuiltin r (arrayFromAsync r recv a b (argument args 2))
  | .arrayFrom => arrayFrom r recv a b (argument args 2)
  | .arrayOf => arrayOf r recv args
  | .arrayIsArray => do return .boolean (← isArray a)
  | .arrayIter kind => arrayIter r recv kind
  | .arrayNext => arrayIteratorNext r recv
  | .arrayToString => arrayToString r recv
  | .array op => arrayMethod r op recv args
  | .stringIter => ClosureIterators.stringIter r recv
  | .stringNext => ClosureIterators.next r .string recv
  | .stringCtor => stringConstructor r none args
  | .stringStatic op => stringStatic r op args
  | .legacyString op => legacyStringMethod r op recv args
  | .stringMethod op => stringMethod r op recv args
  | .jsonParse => JSON.parse r a b
  | .jsonRaw => JSON.rawJSON r a
  | .jsonIsRaw => JSON.isRawJSON a
  | .jsonStringify => JSON.stringify r a b (argument args 2)
  | .argGetter name env => getBindingValue env name false
  | .argSetter name env => do
    setMutableBinding env name a false
    return .undefined
  | .errorCtor kind => do return .object (← errorConstructor r fn none kind args)
  | .errorIsError => do return .boolean (← isError a)
  | .errorString => errorString r recv
  | .mapCtor | .setCtor | .proxyCtor => .raise .typeError
  | .objectCtor => ObjectFn.constructor r fn none a
  | .proxyRevocable => proxyRevocable r a b
  | .reflect op => reflectMethod r op args
  | .objectStatic op => objectMethod r op args
  | .fromEntriesAdder target => fromEntriesAdder r target a b
  | .objectProto op => objectProtoMethod r op recv args
  | .throwTypeError => .raise .typeError
  | .eval => performEval r a false false opts
  | .asyncFunctionCtor => do return .object (← asyncFunctionConstructor r fn none args opts)
  | .functionCtor => do return .object (← functionConstructor r fn none args opts)
  | .functionString => functionToString recv
  | .functionProto => return .undefined
  | .functionApply => functionApply r recv a b
  | .functionBind => functionBind recv a args.tail
  | .functionCall => functionCall recv a args.tail
  | .functionHasInstance => do return .boolean (← ordinaryHasInstance r recv a)
  | .math op => mathMethod r op args
  | .mathRandom => do return .number (← Program.issue (.random r.identity))
  | .normalize => normalize r recv a
  | .dateCtor => dateCall r
  | .dateNow => do return .number (← dateNow)
  | .dateParse => dateParse r a
  | .dateUTC => dateUTC r args
  | .date op => dateMethod r op recv args
  | .localDate op => localDateMethod r op recv args
  | .stringLower => toLowerCase r recv
  | .stringUpper => toUpperCase r recv
  | .booleanCtor => booleanConstructor r none a
  | .booleanValue => do return .boolean (← thisBooleanValue recv)
  | .booleanString => booleanToString recv
  | .numberCtor => numberConstructor r none args
  | .numberValue => do return .number (← thisNumberValue recv)
  | .numberString => numberToString r recv a
  | .numberExponential => NumberFormat.toExponential r recv a
  | .numberFixed => NumberFormat.toFixed r recv a
  | .numberPrecision => NumberFormat.toPrecision r recv a
  | .numberIsNaN => return .boolean (numberIsNaN a)
  | .numberIsFinite => return .boolean (numberIsFinite a)
  | .numberIsInteger => return .boolean (numberIsInteger a)
  | .numberIsSafe => return .boolean (numberIsSafeInteger a)
  | .bigintCtor => bigintConstructor r a
  | .bigintValue => do return .bigint (← thisBigIntValue recv)
  | .bigintString => bigintToString r recv a
  | .bigintAsIntN => do return .bigint (← interpret (asIntN r.options a b))
  | .bigintAsUintN => do return .bigint (← interpret (asUintN r.options a b))
  | .symbolCtor => symbolConstructor r a
  | .symbolFor => symbolFor r a
  | .symbolKeyFor => symbolKeyFor a
  | .symbolDescription => symbolDescription recv
  | .symbolString => symbolToString recv
  | .symbolValue => do return .symbol (← thisSymbolValue recv)
  | .species | .iteratorIdentity => return recv
  | .mapGroupBy => CollectionCost.Grouping.indexed r a b
  | .map op => ClosureIterators.mapMethod r op recv args
  | .set op => ClosureIterators.setMethod r op recv args
  | .forInNext => Enumeration.dispatch r recv
  | .mapNext => ClosureIterators.next r .map recv
  | .setNext => ClosureIterators.next r .set recv

def builtinConstruct (r : Realm) (fn : ObjectId) (code : Builtin)
    (args : List Value) (nt : ObjectId) (opts : ScriptSyntax.Options := {}) : Option (Program ObjectId) :=
  let a := argument args 0
  match code with
  | .generatorFunctionCtor asyncMode => some (generatorFunctionConstructor r fn (some nt) asyncMode args opts)
  | .defaultClassConstructor => some (defaultClassConstructor r fn (some nt) args)
  | .regExpCtor => some (regExpConstructor r fn (some nt) a (argument args 1))
  | .promiseCtor => some (promiseConstructor r (some nt) a)
  | .weakCtor kind => some (weakConstructor r kind (some nt) args)
  | .iteratorCtor => some (iteratorConstructor r (some nt))
  | .disposableCtor mode => some (disposableConstructor r mode (some nt))
  | .arrayBufferCtor shared => some (arrayBufferConstructor r shared (some nt) args)
  | .typedArrayCtor e => some (typedArrayConstructor r e (some nt) args)
  | .dataViewCtor => some (dataViewConstructor r (some nt) args)
  | .dateCtor => some (dateConstructor r nt args)
  | .asyncFunctionCtor => some (asyncFunctionConstructor r fn (some nt) args opts)
  | .functionCtor => some (functionConstructor r fn (some nt) args opts)
  | .numberCtor => some (do requireObject (← numberConstructor r (some nt) args))
  | .booleanCtor => some (do requireObject (← booleanConstructor r (some nt) a))
  | .bigintCtor | .symbolCtor => some (.raise .typeError)
  | .arrayCtor => some (arrayConstructor r fn (some nt) args)
  | .stringCtor => some (do requireObject (← stringConstructor r (some nt) args))
  | .errorCtor kind => some (errorConstructor r fn (some nt) kind args)
  | .mapCtor => some (mapConstructor r (some nt) a)
  | .setCtor => some (setConstructor r (some nt) a)
  | .proxyCtor => some (proxyCreate a (argument args 1))
  | .objectCtor => some (do requireObject (← ObjectFn.constructor r fn (some nt) a))
  | _ => none

def builtinBody (fn : ObjectId) (c : Cell) (code : Builtin) (m : Method α)
    (opts : ScriptSyntax.Options := {}) : Option (Program α) :=
  match m with
  | .call recv args => c.realm.map fun r =>
    withContext { realm := r, function := some fn } (exposeThrow r (builtinCall r fn code recv args opts))
  | .construct args nt =>
    if c.constructor then c.realm.bind fun r =>
      (builtinConstruct r fn code args nt opts).map fun p =>
        withContext { realm := r, function := some fn } (exposeThrow r p)
    else none
  | m => ordinaryBody fn c m

def revokerMethod (fn : ObjectId) (c : Cell) (slot : Option ObjectId) :
    Method α → Option (Program α)
  | .call .. => c.realm.map fun r =>
    withContext {realm := r, function := some fn} (revoke fn c slot)
  | m => ordinaryBody fn c m

def runtimeDispatch (initial : Realm) (host : Host := {})
    (sortPolicy : Option Sort.Policy := none) (opts : ScriptSyntax.Options := {}) : Dispatch where
  sortPolicy := sortPolicy
  host := host
  body := fun stack o c m =>
    match c.flavor with
    | .moduleNamespace mid names =>
      moduleNamespaceBody ((stack.head?.map ExecutionContext.realm).getD initial) o c mid names m
    | .mappedArguments map => argumentsBody o c map m
    | .unbackedTypedArray =>
      typedArrayBody ((stack.head?.map ExecutionContext.realm).getD initial) o c m
    | .hostExotic => host.exoticBody stack o c m
    | .builtin code => builtinBody o c code m opts
    | .revoker slot => revokerMethod o c slot m
    | _ =>
      let r := (stack.head?.map ExecutionContext.realm).getD initial
      if c.typedArray.isSome then typedArrayBody r o c m
      else (objectDispatch r).body stack o c m

end Ecma262.Runtime
