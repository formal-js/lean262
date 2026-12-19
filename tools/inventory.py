"""Source index. Associations are pointers for review, never claims of completeness."""
import bisect, csv, html, io, re, sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]
src = (root/"spec/spec.html").read_text()
newlines = [m.start() for m in re.finditer("\n", src)]
rows = {}
stack = []
for t in re.finditer(r'</?emu-(clause|annex|alg|grammar)\b([^>]*)>', src):
    kind, attrs = t.groups()
    closing = t[0].startswith("</")
    if kind in ("grammar","alg"):
        if not closing and stack:
            row = rows[stack[-1]]
            if kind=="alg": row["alg_blocks"] += 1
            elif attrs==' type="definition"': row["grammar_blocks"] += 1
        continue
    if closing:
        stack.pop()
        continue
    a = dict(re.findall(r'([\w-]+)="([^"]*)"',attrs))
    key = a["id"]
    assert key not in rows
    heading = re.match(r'\s*<h1[^>]*>(.*?)</h1>',src[t.end():t.end()+4096],re.S)
    assert heading,key
    title = " ".join(html.unescape(re.sub('<[^>]*>', '', heading[1])).split())
    rows[key] = dict(line=1+bisect.bisect_left(newlines,t.start()),id=key,
                     parent=stack[-1] if stack else "",kind=a.get("type",kind),title=title,
                     alg_blocks=0,grammar_blocks=0,review="open",lean="")
    stack.append(key)
assert not stack
assert sum(r["grammar_blocks"] for r in rows.values())==90

def link(key,decl):
    r=rows["sec-"+key]
    assert not r["lean"],key
    r.update(review="linked", lean="Ecma262."+decl)
def group(ns,items):
    for line in items.strip().splitlines():
        key,decl=line.split()
        link(key,(ns+"." if ns else "")+decl)
for typ in ("BigInt","Number"):
    for key in rows:
        start="sec-numeric-types-"+typ.lower()+"-"
        if key.startswith(start):
            method=key[len(start):]
            if typ == "Number" and method == "multiply":
                method = "multiplySteps"
            link(key[4:],typ+"."+("ToString" if method=="tostring" else method))
    link(typ.lower()+"bitwiseop",typ+".bitwiseOp")
group("", """
grammar-notation Grammar.Derivation
ecmascript-language-lexical-grammar Grammar.Scan
rules-of-automatic-semicolon-insertion Grammar.ASI.Steps
ecmascript-language-types Value
ecmascript-language-types-string-type JSString
ecmascript-language-types-number-type Number
ecmascript-language-types-bigint-type BigInt.add
stringindexof JSString.indexOf
stringlastindexof JSString.lastIndexOf
utf16encodecodepoint UTF16.encode
utf16decodesurrogatepair UTF16.pair
codepointat UTF16.codePointAt
stringtocodepoints UTF16.stringToCodePoints
isstringwellformedunicode UTF16.wellFormed
string.prototype.towellformed UTF16.toWellFormed
completion-record-specification-type Completion
normalcompletion Completion.normal
throwcompletion Completion.throw
returncompletion Completion.returnValue
updateempty Completion.updateEmpty
loopcontinues Completion.loopContinues
sametype Value.sameType
samevalue Value.sameValue
samevaluezero Value.sameValueZero
samevaluenonnumber Value.sameValueNonNumber
isstrictlyequal Value.isStrictlyEqual
canonicalizekeyedcollectionkey Value.canonicalizeKeyedCollectionKey
toboolean Value.toBoolean
requireobjectcoercible Value.requireObjectCoercible
stringtonumber NumericText.stringToNumber
stringtobigint NumericText.stringToBigInt
roundmvresult NumericText.roundMVResult
tostring toJSString
bigint.asintn asIntN
bigint.asuintn asUintN
isfinite-number globalIsFinite
isnan-number globalIsNaN
number.isfinite numberIsFinite
number.isinteger numberIsInteger
number.isnan numberIsNaN
number.issafeinteger numberIsSafeInteger
property-descriptor-specification-type Descriptor
isaccessordescriptor Descriptor.isAccessor
isdatadescriptor Descriptor.isData
isgenericdescriptor Descriptor.isGeneric
completepropertydescriptor Descriptor.complete
validateandapplypropertydescriptor Descriptor.validate
iscompatiblepropertydescriptor Descriptor.compatible
ordinarygetownproperty Ordinary.own
ordinarydefineownproperty Ordinary.defineOwnProperty
ordinarydelete Ordinary.delete
ordinaryownpropertykeys Ordinary.ownPropertyKeys
ordinaryisextensible Ordinary.extensible
ordinarypreventextensions Ordinary.preventExtensions
reference-record-specification-type Reference
ispropertyreference Reference.isProperty
isunresolvablereference Reference.isUnresolvable
issuperreference Reference.isSuper
isprivatereference Reference.isPrivate
getthisvalue Reference.getThisValue
declarative-environment-records Declarative
function-environment-records FunctionEnv
newdeclarativeenvironment Declarative.create
newobjectenvironment ObjectEnv.mk
newglobalenvironment GlobalEnv.create
newfunctionenvironment FunctionEnv.create
bindthisvalue FunctionEnv.bindThis
newprivateenvironment PrivateEnv.create
resolve-private-identifier PrivateEnv.resolve
disposableresource-records DisposableResource
memory-model-fundamentals Memory.Event
""")
for op in """toPrimitive ordinaryToPrimitive toNumeric toNumber toBigInt numberToBigInt
toIntegerOrInfinity snapToInteger toFixedSizeInteger toInt32 toUint32 toInt16 toUint16
toInt8 toUint8 toUint8Clamp toBigInt64 toBigUint64 toLength toIndex toAbsoluteIndex
toClampedIndex toPropertyKey canonicalNumericIndexString isLessThan isLooselyEqual
applyStringOrNumericBinaryOperator""".split():
    link(op.lower(),op)
for env,ns in [("declarative","Declarative"),("function","FunctionEnv"),("object","ObjectEnv"),("global","GlobalEnv")]:
    items={"hasthisbinding":"hasThis","hassuperbinding":"hasSuper"}
    if env!="function":items["withbaseobject"]="withBaseObject"
    if env in ["function","global"]:items["getthisbinding"]="getThis"
    if env=="declarative":
        items.update({"hasbinding-n":"hasBinding","createmutablebinding-n-d":"createMutable",
          "createimmutablebinding-n-s":"createImmutable","initializebinding-n-v":"initializeBinding",
          "setmutablebinding-n-v-s":"setMutable","getbindingvalue-n-s":"get","deletebinding-n":"delete"})
    for key,decl in items.items():link(env+"-environment-records-"+key,ns+"."+decl)
group("Memory.Execution","""
composewriteeventbytes Compose
valueofreadevent valueOfRead
agent-order agentOrder
reads-bytes-from validSources
reads-from readsFrom
host-synchronizes-with validHost
synchronizes-with synchronizes
happens-before hb
valid-chosen-reads validChosen
coherent-reads coherent
tear-free-aligned-reads tearFree
memory-order memoryOrder
races race
data-races dataRace
data-race-freedom raceFree
""")
group("Buffer","""
isunsignedelementtype Element.unsigned
isunclampedintegerelementtype Element.unclampedInteger
isbigintelementtype Element.big
isnotearconfiguration Element.noTear
rawbytestonumeric rawBytesToNumeric
numerictorawbytes numericToRawBytes
bytelistbitwiseop byteListBitwiseOp
bytelistequal byteListEqual
math.fround fround
math.f16round f16round
""")
for op in """day timeWithinDay dayFromYear timeFromYear yearFromTime dayWithinYear isLeapYear
monthFromTime dateFromTime weekDay hourFromTime minuteFromTime secondFromTime millisecondFromTime
makeTime makeDay makeDate makeFullYear timeClip""".split():
    link(op.lower(),"Date."+op)
group("Collections","""
set-records SetRecord
getsetrecord getSetRecord
setdatahas setHas
setdataindex setIndex
setdatasize size
""")
for typ in ["map","set"]:
    link("get-"+typ+".prototype.size","Runtime.ClosureIterators."+typ+"Method")
    link("create"+typ+"iterator","Runtime.ClosureIterators.create"+typ.capitalize()+"Iterator")
    names = "clear delete foreach entries keys values has ".split()
    names += ["add"] if typ=="set" else ["get","set","getorinsert","getorinsertcomputed"]
    for name in names:
        link(typ+".prototype."+name,"Runtime.ClosureIterators."+typ+"Method")
for op in ["difference","intersection","isdisjointfrom","issubsetof","issupersetof","symmetricdifference","union"]:
    link("set.prototype."+op,"Runtime.setCombine")
for name in "abs ceil floor trunc round clz32 sign sqrt imul pow max min".split():
    link("math."+name,"Math."+name)
link("math.sumprecise","Runtime.sumPrecise")
for name in "acos acosh asin asinh atan atanh cbrt cos cosh exp expm1 log log1p log2 log10 sin sinh tan tanh".split():
    link("math."+name,"Math.unary")
for name in "atan2 hypot".split():
    link("math."+name,"Math."+name)
link("math.random","Math.RandomStreams")
for name in "e ln10 ln2 log10e log2e pi sqrt1_2 sqrt2".split():
    link("math."+name,"Math.constantProperty")
group("Runtime","""
frompropertydescriptor fromPropertyDescriptor
topropertydescriptor toPropertyDescriptor
toobject toObject
isarray isArray
iscallable isCallable
isconstructor isConstructor
isextensible-o isExtensible
isregexp isRegExp
get-o-p get
getv getV
set-o-p-v-throw set
createdataproperty createDataProperty
createdatapropertyorthrow createDataPropertyOrThrow
createnonenumerabledatapropertyorthrow createNonEnumerableDataPropertyOrThrow
definepropertyorthrow definePropertyOrThrow
deletepropertyorthrow deletePropertyOrThrow
getmethod getMethod
hasproperty hasProperty
hasownproperty hasOwnProperty
call call
construct construct
createarrayfromlist createArrayFromList
lengthofarraylike lengthOfArrayLike
createlistfromarraylike createListFromArrayLike
ordinarygetprototypeof ordinaryBody
ordinarysetprototypeof ordinarySetPrototypeOf
ordinaryhasproperty ordinaryHas
ordinaryget ordinaryGet
ordinaryset ordinarySet
ordinarysetwithowndescriptor ordinarySetWithOwnDescriptor
ordinaryobjectcreate ordinaryObjectCreate
bound-function-exotic-objects-call-thisargument-argumentslist boundBody
bound-function-exotic-objects-construct-argumentslist-newtarget boundBody
boundfunctioncreate boundFunctionCreate
array-exotic-objects-defineownproperty-p-desc arrayDefine
arraycreate arrayCreate
arraysetlength arraySetLength
string-exotic-objects-getownproperty-p stringOwn
string-exotic-objects-defineownproperty-p-desc stringDefine
string-exotic-objects-ownpropertykeys stringKeys
stringcreate stringCreate
stringgetownproperty stringGetOwnProperty
immutable-prototype-exotic-objects-setprototypeof-v immutableBody
set-immutable-prototype immutableBody
validatenonrevokedproxy validateNonRevokedProxy
proxycreate proxyCreate
""")
for name in ["getprototypeof","setprototypeof-v","isextensible","preventextensions",
             "getownproperty-p","defineownproperty-p-desc","hasproperty-p","get-p-receiver",
             "set-p-v-receiver","delete-p","ownpropertykeys"]:
    link("ordinary-object-internal-methods-and-internal-slots-"+name,"Runtime.ordinaryBody")
for line in """getprototypeof getProto
setprototypeof-v setProto
isextensible extensible
preventextensions prevent
getownproperty-p own
defineownproperty-p-desc defineOwn
hasproperty-p has
get-p-receiver get
set-p-v-receiver set
delete-p delete
ownpropertykeys ownKeys
call-thisargument-argumentslist applyTrap
construct-argumentslist-newtarget constructTrap""".splitlines():
    name,decl=line.split()
    link("proxy-object-internal-methods-and-internal-slots-"+name,"Runtime.Proxy."+decl)
for name in "apply construct defineProperty deleteProperty get getOwnPropertyDescriptor getPrototypeOf has isExtensible ownKeys preventExtensions set setPrototypeOf".split():
    link("reflect."+name.lower(),"Runtime.Reflect."+name)
group("Runtime","""
proxy-target-handler proxyConstructor
proxy.revocable ProxyAudit.Installed.revocable_iff
invoke invokeValue
setintegritylevel setIntegrityLevel
testintegritylevel testIntegrityLevel
enumerableownproperties enumerableOwnProperties
getownpropertykeys getOwnPropertyKeys
objectdefineproperties objectDefineProperties
getfunctionrealm getFunctionRealm
getprototypefromconstructor getPrototypeFromConstructor
ordinarycreatefromconstructor ordinaryCreateFromConstructor
speciesconstructor speciesConstructor
arrayspeciescreate arraySpeciesCreate
copydataproperties copyDataProperties
ordinaryhasinstance ordinaryHasInstance
instanceofoperator instanceOfOperator
object-value ObjectFn.constructor
object.assign ObjectFn.assign
object.create ObjectFn.create
object.defineproperties ObjectFn.defineProperties
object.defineproperty ObjectFn.defineProperty
object.getownpropertydescriptor ObjectFn.getOwnPropertyDescriptor
object.getownpropertydescriptors ObjectFn.getOwnPropertyDescriptors
object.getownpropertynames ObjectFn.listKeys
object.getownpropertysymbols ObjectFn.listKeys
object.getprototypeof ObjectFn.getPrototypeOf
object.setprototypeof ObjectFn.setPrototypeOf
object.hasown ObjectFn.hasOwn
object.is ObjectFn.same
object.isextensible ObjectFn.extensible
object.isfrozen ObjectFn.test
object.issealed ObjectFn.test
object.freeze ObjectFn.restrict
object.seal ObjectFn.restrict
object.preventextensions ObjectFn.preventExtensions
object.entries ObjectFn.enumerate
object.keys ObjectFn.enumerate
object.values ObjectFn.enumerate
object.prototype.hasownproperty ObjectProto.hasOwn
object.prototype.isprototypeof ObjectProto.isPrototypeOf
object.prototype.propertyisenumerable ObjectProto.propertyIsEnumerable
object.prototype.tolocalestring ObjectProto.localeString
object.prototype.tostring ObjectProto.stringify
object.prototype.valueof ObjectProto.valueOf
get-object.prototype.__proto__ ObjectFn.getPrototypeOf
set-object.prototype.__proto__ ObjectProto.setProto
object.prototype.__defineGetter__ ObjectProto.legacyDefine
object.prototype.__defineSetter__ ObjectProto.legacyDefine
object.prototype.__lookupGetter__ ObjectProto.legacyLookup
object.prototype.__lookupSetter__ ObjectProto.legacyLookup
""")
group("Runtime","""
iterator-records IteratorRecord
getiteratordirect getIteratorDirect
getiteratorfrommethod getIteratorFromMethod
getiterator getIterator
getiteratorflattenable getIteratorFlattenable
iteratornext IteratorRecord.next
iteratorcomplete iteratorComplete
iteratorvalue iteratorValue
iteratorstep IteratorRecord.step
iteratorstepvalue IteratorRecord.stepValue
iteratorclose IteratorRecord.close
iteratorcloseall iteratorCloseAll
ifabruptcloseiterator IteratorRecord.onAbrupt
ifabruptcloseiterators ifAbruptCloseIterators
createiterresultobject createIterResultObject
iteratortolist IteratorRecord.toList
add-entries-from-iterable addEntriesFromIterable
object.fromentries fromEntries
add-value-to-keyed-group addToGroup
groupby groupBy
object.groupby objectGroupBy
""")
group("Runtime","""
map-iterable mapConstructor
set-iterable setConstructor
map.groupby mapGroupBy
get-map-%symbol.species% builtinCall
get-set-%symbol.species% builtinCall
map.prototype installCollectionConstructor
set.prototype installCollectionConstructor
map.prototype.constructor installCollectionConstructor
set.prototype.constructor installCollectionConstructor
map.prototype-%symbol.iterator% installMap
set.prototype-%symbol.iterator% installSet
map.prototype-%symbol.tostringtag% installMap
set.prototype-%symbol.tostringtag% installSet
%mapiteratorprototype%-object installMap
%setiteratorprototype%-object installSet
%mapiteratorprototype%.next ClosureIterators.next
%setiteratorprototype%.next ClosureIterators.next
%mapiteratorprototype%-%symbol.tostringtag% installMap
%setiteratorprototype%-%symbol.tostringtag% installSet
execution-contexts ExecutionContext
getactivescriptormodule getActiveScriptOrModule
getglobalobject getGlobalObject
preparefortailcall prepareForTailCall
function.prototype.apply functionApply
function.prototype.bind functionBind
function.prototype.call functionCall
function.prototype-%symbol.hasinstance% builtinCall
setfunctionlength setFunctionLength
setfunctionname setFunctionName
createbuiltinfunction createBuiltinFunction
built-in-function-objects-call-thisargument-argumentslist builtinBody
built-in-function-objects-construct-argumentslist-newtarget builtinBody
builtincallorconstruct builtinBody
createintrinsics createCoreIntrinsics
addrestrictedfunctionproperties addRestrictedFunctionProperties
%throwtypeerror% createCoreIntrinsics
iterator.prototype-%symbol.iterator% builtinCall
reflect-%symbol.tostringtag% installReflection
reflect-object ReflectAudit.Installed.dispatch
object.prototype installObject
object.prototype.constructor installObject
object.prototype.__proto__ installObject
properties-of-the-function-prototype-object installFunctionMethods
properties-of-the-map-prototype-object installMap
properties-of-the-set-prototype-object installSet
""")
group("","""
environment-records Environment
object-environment-records ObjectEnv
global-environment-records GlobalEnv
module-environment-records ModuleEnv
newmoduleenvironment ModuleEnv.create
module-environment-records-hasthisbinding Environment.hasThis
private-names PrivateName
privateenvironment-records PrivateEnv
""")
group("Runtime","""
privateelement-specification-type PrivateElement
classfielddefinition-record-specification-type ClassFieldDefinition
privateelementfind privateElementFind
privatefieldadd privateFieldAdd
privatemethodoraccessoradd privateMethodOrAccessorAdd
hostensurecanaddprivateelement hostEnsureCanAddPrivateElement
privateget privateGet
privateset privateSet
definefield defineField
initializeinstanceelements initializeInstanceElements
makeprivatereference makePrivateReference
object-environment-records-hasbinding-n objectHasBinding
object-environment-records-createmutablebinding-n-d objectCreateMutable
object-environment-records-initializebinding-n-v objectInitialize
object-environment-records-setmutablebinding-n-v-s objectSetMutable
object-environment-records-getbindingvalue-n-s objectGetBinding
object-environment-records-deletebinding-n objectDeleteBinding
global-environment-records-hasbinding-n hasBinding
global-environment-records-createmutablebinding-n-d createBinding
global-environment-records-createimmutablebinding-n-s createBinding
global-environment-records-initializebinding-n-v initializeBinding
global-environment-records-setmutablebinding-n-v-s setMutableBinding
global-environment-records-getbindingvalue-n-s getBindingValue
global-environment-records-deletebinding-n deleteBinding
haslexicaldeclaration hasLexicalDeclaration
hasrestrictedglobalproperty hasRestrictedGlobalProperty
candeclareglobalvar canDeclareGlobalVar
candeclareglobalfunction canDeclareGlobalFunction
createglobalvarbinding createGlobalVarBinding
createglobalfunctionbinding createGlobalFunctionBinding
module-environment-records-getbindingvalue-n-s getBindingValue
module-environment-records-getthisbinding getThisBinding
createimportbinding createImportBinding
getidentifierreference getIdentifierReference
resolvebinding resolveBinding
getthisenvironment getThisEnvironment
resolvethisbinding resolveThisBinding
getnewtarget getNewTarget
getsuperbase getSuperBase
getvalue readOperand
putvalue putValue
initializereferencedbinding initializeReferencedBinding
evaluate-property-access-with-expression-key evaluatePropertyAccessWithExpressionKey
evaluate-property-access-with-identifier-key evaluatePropertyAccessWithIdentifierKey
evaluatenew evaluateNew
evaluatecall evaluateCall
getsuperconstructor getSuperConstructor
makesuperpropertyreference makeSuperPropertyReference
super-keyword-runtime-semantics-evaluation superCall
new-operator-runtime-semantics-evaluation evaluateNew
delete-operator-runtime-semantics-evaluation deleteOperand
typeof-operator-runtime-semantics-evaluation typeofOperand
""")
for op in "postfix-increment postfix-decrement prefix-increment prefix-decrement".split():
    link(op+"-operator-runtime-semantics-evaluation","Runtime.update")
for op in "void unary-plus unary-minus bitwise-not logical-not".split():
    link(op+"-operator-runtime-semantics-evaluation","Runtime.unary")
group("Grammar","""
identifiercodepoint identifierCodePoint
identifiercodepoints identifierCodePoints
identifier-names-static-semantics-early-errors identifierCharAllowed
identifiers-static-semantics-early-errors validIdentifier
static-semantics-stringvalue identifierStringValue
numeric-literals-early-errors validNumeric
string-literals-early-errors validString
numericvalue numericValue
static-semantics-sv stringSV
string-literals-static-semantics-mv unicodeEscape
literals-runtime-semantics-evaluation literalValue
""")
group("Runtime","""
evaluation Syntax.Evaluates
identifiers-runtime-semantics-evaluation Syntax.identifier
this-keyword-runtime-semantics-evaluation resolveThisBinding
grouping-operator-runtime-semantics-evaluation Syntax.production
property-accessors-runtime-semantics-evaluation Syntax.production
function-calls-runtime-semantics-evaluation Syntax.callExpr
runtime-semantics-argumentlistevaluation argumentListEvaluation
optional-chaining-evaluation optionalChain
optional-chaining-chain-evaluation chainEvaluation
meta-properties-runtime-semantics-evaluation getNewTarget
update-expressions-static-semantics-early-errors Syntax.updateExpr
delete-operator-static-semantics-early-errors Syntax.prefixExpr
assignment-operators-static-semantics-early-errors Syntax.assignment
evaluatestringornumericbinaryexpression binaryExpression
relational-operators-runtime-semantics-evaluation compareExpression
equality-operators-runtime-semantics-evaluation compareExpression
binary-logical-operators-runtime-semantics-evaluation logicalExpression
conditional-operator-runtime-semantics-evaluation conditional
assignment-operators-runtime-semantics-evaluation Syntax.assignment
comma-operator-runtime-semantics-evaluation comma
""")
for key in """exp-operator multiplicative-operators addition-operator-plus subtraction-operator-minus
left-shift-operator signed-right-shift-operator unsigned-right-shift-operator binary-bitwise-operators""".split():
    link(key+"-runtime-semantics-evaluation","Runtime.binaryExpression")
group("Runtime","""
throw-an-exception thrownValue
error-message errorConstructor
nativeerror errorConstructor
aggregate-error errorConstructor
suppressederror errorConstructor
error.iserror isError
error.prototype.tostring errorString
installerrorcause installErrorCause
adddisposableresource addDisposableResource
getdisposemethod getDisposeMethod
disposeresources disposeResources
statement-semantics-runtime-semantics-evaluation sequence
block-runtime-semantics-evaluation blockStatement
blockdeclarationinstantiation blockDeclarationInstantiation
let-and-const-declarations-runtime-semantics-evaluation lexicalDeclaration
bindingevaluation bindingEvaluation
variable-statement-runtime-semantics-evaluation variableStatement
empty-statement-runtime-semantics-evaluation emptyStatement
expression-statement-runtime-semantics-evaluation expressionStatement
if-statement-runtime-semantics-evaluation ifStatement
runtime-semantics-dowhileloopevaluation doWhileLoop
runtime-semantics-whileloopevaluation whileLoop
runtime-semantics-forloopevaluation forLoop
forbodyevaluation forBody
createperiterationenvironment createPerIterationEnvironment
runtime-semantics-fordeclarationbindinginstantiation forDeclarationInstantiation
continue-statement-runtime-semantics-evaluation continueStatement
break-statement-runtime-semantics-evaluation breakStatement
return-statement-runtime-semantics-evaluation returnStatement
with-statement-runtime-semantics-evaluation withStatement
runtime-semantics-caseblockevaluation caseBlockEvaluation
runtime-semantics-caseclauseisselected caseSelected
switch-statement-runtime-semantics-evaluation switchStatement
labelled-statements-runtime-semantics-evaluation labelled
runtime-semantics-labelledevaluation breakable
throw-statement-runtime-semantics-evaluation throwStatement
runtime-semantics-catchclauseevaluation catchClause
try-statement-runtime-semantics-evaluation tryStatement
""")
for err in ("error","nativeerror","aggregate-error","suppressederror"):
    for suffix in ("",".name",".message",".constructor"):
        link(err+".prototype"+suffix, "Runtime.installErrors")
group("Runtime","""
asynciteratorclose asyncIteratorClose
ifabruptcloseasynciterator ifAbruptCloseAsyncIterator
runtime-semantics-fordeclarationbindinginitialization forDeclarationBindingInitialization
runtime-semantics-forinofloopevaluation forInOf
runtime-semantics-forinofheadevaluation forHead
runtime-semantics-forin-div-ofbodyevaluation-lhs-stmt-iterator-lhskind-labelset forInOfBody
for-in-and-for-of-statements-runtime-semantics-evaluation forBinding
enumerate-object-properties Enumeration.Allowed
createforiniterator createForInIterator
%foriniteratorprototype%-object createCoreIntrinsics
%foriniteratorprototype%.next forInNext
properties-of-for-in-iterator-instances ForInIterator
directive-prologues-and-the-use-strict-directive directiveCandidates
scriptisstrict scriptIsStrict
scripts-static-semantics-early-errors ScriptSyntax.scriptBody
script-semantics-runtime-semantics-evaluation ScriptSyntax.production
runtime-semantics-scriptevaluation scriptEvaluation
globaldeclarationinstantiation globalDeclarationInstantiation
block-static-semantics-early-errors ScriptSyntax.block
let-and-const-declarations-static-semantics-early-errors ScriptSyntax.lexical
switch-statement-static-semantics-early-errors ScriptSyntax.switchBlock
try-statement-static-semantics-early-errors ScriptSyntax.handler
for-statement-static-semantics-early-errors ScriptSyntax.forTail
for-in-and-for-of-statements-static-semantics-early-errors ScriptSyntax.forInOfStatement
continue-statement-static-semantics-early-errors ScriptSyntax.scriptBody
break-statement-static-semantics-early-errors ScriptSyntax.scriptBody
with-statement-static-semantics-early-errors ScriptSyntax.production
static-semantics-containsusing ScriptBody.usingDecl
""")
group("Runtime","""
ecmascript-function-objects FunctionSlots
ecmascript-function-objects-call-thisargument-argumentslist ordinaryCall
prepareforordinarycall prepareForOrdinaryCall
ordinarycallbindthis ordinaryCallBindThis
runtime-semantics-evaluatebody evaluateFunctionBody
ordinarycallevaluatebody evaluateFunctionBody
ecmascript-function-objects-construct-argumentslist-newtarget ordinaryConstruct
ordinaryfunctioncreate ordinaryFunctionCreate
makeconstructor makeConstructor
makeclassconstructor makeClassConstructor
makemethod makeMethod
definemethodproperty defineMethodProperty
functiondeclarationinstantiation functionDeclarationInstantiation
arguments-exotic-objects argumentsBody
arguments-exotic-objects-getownproperty-p argumentsOwn
arguments-exotic-objects-defineownproperty-p-desc argumentsDefine
arguments-exotic-objects-get-p-receiver argumentsGet
arguments-exotic-objects-set-p-v-receiver argumentsSet
arguments-exotic-objects-delete-p argumentsDelete
createunmappedargumentsobject createUnmappedArgumentsObject
createmappedargumentsobject createMappedArgumentsObject
makearggetter makeArgGetter
makeargsetter makeArgSetter
parameter-lists-static-semantics-early-errors validParameterNames
static-semantics-issimpleparameterlist simpleParameters
static-semantics-hasinitializer formalHasInitializer
static-semantics-expectedargumentcount expectedArgumentCount
function-definitions-static-semantics-early-errors ScriptSyntax.checkOrdinaryFunction
static-semantics-functionbodycontainsusestrict scriptIsStrict
runtime-semantics-evaluatefunctionbody evaluateFunctionBody
runtime-semantics-instantiateordinaryfunctiondeclaration instantiateOrdinaryFunctionDeclaration
runtime-semantics-instantiateordinaryfunctionexpression instantiateOrdinaryFunctionExpression
function-definitions-runtime-semantics-evaluation evaluateFunctionStatementList
runtime-semantics-instantiatefunctiondeclaration instantiateOrdinaryFunctionDeclaration
runtime-semantics-iteratorbindinginitialization bindParameters
""")
group("Runtime","""
static-semantics-containsexpression containsExpression
static-semantics-hasname IR.Expr.hasName
static-semantics-isfunctiondefinition IR.Expr.functionDefinition
isanonymousfunctiondefinition IR.Expr.isAnonymousFunctionDefinition
runtime-semantics-namedevaluation IR.Expr.rhs
arrow-function-definitions-static-semantics-early-errors ScriptSyntax.functionPiece
static-semantics-concisebodycontainsusestrict ScriptSyntax.conciseBodyContainsUseStrict
runtime-semantics-evaluateconcisebody evaluateFunctionBody
runtime-semantics-instantiatearrowfunctionexpression instantiateArrowFunctionExpression
arrow-function-definitions-runtime-semantics-evaluation ScriptSyntax.arrowExpression
""")
link("arrow-function-definitions","Grammar.Refines")
group("Runtime","""
isintailposition Tail.isInTailPosition
static-semantics-hascallintailposition Tail.hasCallInTailPosition
""")
group("Runtime.URI","""
decodeuri-encodeduri decodeURI
decodeuricomponent-encodeduricomponent decodeURIComponent
encodeuri-uri encodeURI
encodeuricomponent-uricomponent encodeURIComponent
encode encode
decode decode
parsehexoctet parseHexOctet
""")
group("Runtime.ParseGlobals","""
parsefloat-string parseFloat
parseint-string-radix parseInt
""")
group("Runtime.ArrayFn","""
array.prototype.at getAt
array.prototype.concat concat
isconcatspreadable isConcatSpreadable
array.prototype.copywithin copyWithin
array.prototype.every quantify
array.prototype.fill fill
array.prototype.filter filter
array.prototype.find find
array.prototype.findindex find
array.prototype.findlast find
array.prototype.findlastindex find
findviapredicate findViaPredicate
array.prototype.flat flat
flattenintoarray flattenIntoArray
array.prototype.flatmap flatMap
array.prototype.foreach forEach
array.prototype.includes includes
array.prototype.indexof indexOf
array.prototype.join join
joinindexedproperties joinIndexedProperties
array.prototype.lastindexof lastIndexOf
array.prototype.map map
array.prototype.pop pop
array.prototype.push push
array.prototype.reduce reduce
array.prototype.reduceright reduce
array.prototype.reverse reverse
array.prototype.shift shift
array.prototype.slice slice
array.prototype.some quantify
array.prototype.splice splice
array.prototype.toreversed toReversed
array.prototype.tospliced toSpliced
array.prototype.unshift unshift
array.prototype.with replaceAt
""")
group("Runtime","""
symboldescriptivestring symbolDescriptiveString
string-constructor-string-value stringConstructor
string.fromcharcode StringFn.fromCharCode
string.fromcodepoint StringFn.fromCodePoint
string.raw StringFn.raw
string.prototype.at StringFn.atIndex
string.prototype.charat StringFn.charAt
string.prototype.charcodeat StringFn.charCodeAt
string.prototype.codepointat StringFn.codePointAt
string.prototype.concat StringFn.concat
string.prototype.endswith StringFn.endsWith
string.prototype.includes StringFn.includes
string.prototype.indexof StringFn.indexOf
string.prototype.iswellformed StringFn.isWellFormed
string.prototype.lastindexof StringFn.lastIndexOf
string.prototype.padend StringFn.pad
string.prototype.padstart StringFn.pad
stringpaddingbuiltinsimpl StringFn.pad
stringpad StringFn.stringPad
tozeropaddeddecimalstring StringFn.toZeroPaddedDecimalString
string.prototype.repeat StringFn.repeatString
string.prototype.replace StringFn.replace
getsubstitution StringFn.getSubstitution
string.prototype.replaceall StringFn.replace
string.prototype.slice StringFn.slice
string.prototype.split StringFn.split
string.prototype.startswith StringFn.startsWith
string.prototype.substring StringFn.substring
string.prototype.tostring thisStringValue
string.prototype.trim StringFn.trimString
trimstring StringFn.trimString
string.prototype.trimend StringFn.trimString
string.prototype.trimstart StringFn.trimString
string.prototype.valueof thisStringValue
thisstringvalue thisStringValue
""")
group("Runtime.JSON","""
json.israwjson isRawJSON
json.rawjson rawJSON
json.stringify stringify
json-serialization-record SerializationRecord
serializejsonproperty serializeJSONProperty
quotejsonstring quoteJSONString
unicodeescape unicodeEscape
serializejsonobject serializeJSONObject
serializejsonarray serializeJSONArray
""")
group("Runtime","""
array arrayConstructor
array.from arrayFrom
array.of arrayOf
array.isarray builtinCall
array.prototype installArray
get-array-%symbol.species% builtinCall
array.prototype.constructor installArray
array.prototype.entries arrayIter
array.prototype.keys arrayIter
array.prototype.values arrayIter
array.prototype.tostring arrayToString
array.prototype-%symbol.iterator% installArray
array.prototype-%symbol.unscopables% installArrayUnscopables
createarrayiterator createArrayIterator
%arrayiteratorprototype%.next arrayIteratorNext
%arrayiteratorprototype%-object installArray
%arrayiteratorprototype%-%symbol.tostringtag% installArray
properties-of-array-iterator-instances ArrayIterator
properties-of-the-array-constructor installArray
properties-of-the-array-prototype-object installArray
string.prototype installString
string.prototype.constructor installString
string.prototype-%symbol.iterator% ClosureIterators.stringIter
%stringiteratorprototype%.next ClosureIterators.next
%stringiteratorprototype%-object installString
%stringiteratorprototype%-%symbol.tostringtag% installString
properties-of-the-string-constructor installString
properties-of-the-string-prototype-object installString
json-object installJSON
json-%symbol.tostringtag% installJSON
initializehostdefinedrealm initializeHostDefinedRealm
setdefaultglobalbindings setDefaultGlobalBindings
global-object setDefaultGlobalBindings
globalthis installGlobalValues
value-properties-of-the-global-object-infinity installGlobalValues
value-properties-of-the-global-object-nan installGlobalValues
undefined installGlobalValues
map globalConstructors
set globalConstructors
json setDefaultGlobalBindings
reflect setDefaultGlobalBindings
""")
for key in ("aggregate-error array error evalerror object proxy rangeerror referenceerror "
            "string suppressederror syntaxerror typeerror urierror").split():
    link("constructor-properties-of-the-global-object-"+key, "Runtime.globalConstructors")
group("Runtime","""
number.prototype.toexponential NumberFormat.toExponential
number.prototype.tofixed NumberFormat.toFixed
number.prototype.toprecision NumberFormat.toPrecision
thisnumbervalue thisNumberValue
""")
group("Runtime","""
value-properties-of-the-math-object mathConstants
function-properties-of-the-math-object mathMethods
""")
group("Runtime","""
string.prototype.tolowercase toLowerCase
string.prototype.touppercase toUpperCase
""")
group("Runtime.JSON","""
json.parse parse
ParseJSON parseJSON
json-parse-record ParseRecord
createjsonparserecord createJSONParseRecord
internalizejsonproperty internalizeJSONProperty
shallowestcontainedjsonvalue Script.shallowestContainedJSONValue
static-semantics-jsonarrayliteralcontentnodes Script.jsonArrayLiteralContentNodes
""")
group("Runtime","""
math setDefaultGlobalBindings
math-object MathAudit.install
math-%symbol.tostringtag% installMath
well-known-symbols wellKnownSymbols
globalsymbolregistry-records RegistryEntry
keyforsymbol keyForSymbol
canbeheldweakly canBeHeldWeakly
boolean-constructor-boolean-value booleanConstructor
boolean.prototype.tostring booleanToString
boolean.prototype.valueof thisBooleanValue
thisbooleanvalue thisBooleanValue
symbol-description symbolConstructor
symbol.for symbolFor
symbol.keyfor symbolKeyFor
symbol.prototype.description symbolDescription
symbol.prototype.tostring symbolToString
symbol.prototype.valueof thisSymbolValue
thissymbolvalue thisSymbolValue
symbol.prototype-%symbol.toprimitive% thisSymbolValue
symbol.prototype-%symbol.tostringtag% installSymbol
number-constructor-number-value numberConstructor
number.prototype.tostring numberToString
number.prototype.valueof thisNumberValue
number.parsefloat installNumber
number.parseint installNumber
bigint-constructor-number-value bigintConstructor
bigint.prototype.tostring bigintToString
bigint.prototype.valueof thisBigIntValue
thisbigintvalue thisBigIntValue
bigint.prototype-%symbol.tostringtag% installBigInt
""")
for name in ("Boolean", "Symbol", "Number", "BigInt"):
    base = name.lower()
    link("constructor-properties-of-the-global-object-"+base, "Runtime.globalConstructors")
    for key in (base+".prototype", base+".prototype.constructor",
                "properties-of-the-"+base+"-constructor", "properties-of-the-"+base+"-prototype-object"):
        link(key, "Runtime.install"+name)
for name in ("epsilon max_safe_integer max_value min_safe_integer min_value nan negative_infinity "
             "positive_infinity").split():
    link("number."+name, "Runtime.numberConstants")
for name in ("asyncdispose asynciterator dispose hasinstance isconcatspreadable iterator match "
             "matchall replace search species split toprimitive tostringtag unscopables").split():
    link("symbol."+name, "Runtime.wellKnownSymbols")
link("parsetext","Grammar.TextDerivation")
group("Runtime","""
function-p1-p2-pn-body functionConstructor
createdynamicfunction createDynamicFunctionOfKind
function.prototype.tostring functionToString
hosthassourcetextavailable Host.sourceAvailable
hostgetcodeforeval codeForEval
hostensurecancompilestrings Host.ensureCompile
eval-x builtinCall
performeval performEval
evaldeclarationinstantiation evalDeclarationInstantiation
constructor-properties-of-the-global-object-function globalConstructors
function.prototype.constructor installFunctionMethods
function.prototype installFunctionMethods
properties-of-the-function-constructor installFunctionMethods
function-instances-length setFunctionLength
function-instances-name setFunctionName
function-instances-prototype makeConstructor
""")
group("Runtime","""
date.utc dateUTC
date.prototype.gettime dateMethod
date.prototype.getutcdate DateFn.getUTC
date.prototype.getutcday DateFn.getUTC
date.prototype.getutcfullyear DateFn.getUTC
date.prototype.getutchours DateFn.getUTC
date.prototype.getutcmilliseconds DateFn.getUTC
date.prototype.getutcminutes DateFn.getUTC
date.prototype.getutcmonth DateFn.getUTC
date.prototype.getutcseconds DateFn.getUTC
date.prototype.settime DateFn.store
date.prototype.setutcdate DateFn.setUTC
date.prototype.setutcfullyear DateFn.setUTC
date.prototype.setutchours DateFn.setUTC
date.prototype.setutcmilliseconds DateFn.setUTC
date.prototype.setutcminutes DateFn.setUTC
date.prototype.setutcmonth DateFn.setUTC
date.prototype.setutcseconds DateFn.setUTC
date.prototype.toisostring DateFn.toISOString
date.prototype.tojson DateFn.toJSON
date.prototype.toutcstring DateFn.toUTCString
date.prototype.valueof dateMethod
date.prototype-%symbol.toprimitive% DateFn.symbolToPrimitive
timestring DateFn.timeString
datestring DateFn.dateString
expanded-years DateFn.isoYear
""")
group("Runtime","""
date.prototype.getdate LocalDateFn.get
date.prototype.getday LocalDateFn.get
date.prototype.getfullyear LocalDateFn.get
date.prototype.gethours LocalDateFn.get
date.prototype.getmilliseconds LocalDateFn.get
date.prototype.getminutes LocalDateFn.get
date.prototype.getmonth LocalDateFn.get
date.prototype.getseconds LocalDateFn.get
date.prototype.gettimezoneoffset LocalDateFn.getTimezoneOffset
date.prototype.setdate LocalDateFn.set
date.prototype.setfullyear LocalDateFn.setFullYear
date.prototype.sethours LocalDateFn.set
date.prototype.setmilliseconds LocalDateFn.set
date.prototype.setminutes LocalDateFn.set
date.prototype.setmonth LocalDateFn.set
date.prototype.setseconds LocalDateFn.set
date.prototype.tostring LocalDateFn.toDateString
date.prototype.todatestring localDateMethod
date.prototype.totimestring localDateMethod
timezoneestring LocalDateFn.timeZoneString
todatestring LocalDateFn.toDateString
date.prototype.getyear LocalDateFn.getYear
date.prototype.setyear LocalDateFn.setYear
""")
group("TimeZone","""
time-related-constants nanosecondsPerDay
epoch-nanoseconds EpochNanoseconds
getutcepochnanoseconds getUTCEpochNanoseconds
time-zone-identifiers Database
getnamedtimezoneepochnanoseconds getNamedTimeZoneEpochNanoseconds
getnamedtimezoneoffsetnanoseconds getNamedTimeZoneOffsetNanoseconds
time-zone-identifier-record IdentifierRecord
availablenamedtimezoneidentifiers availableNamedTimeZoneIdentifiers
systemtimezoneidentifier systemTimeZoneIdentifier
localtime localTime
utc-t utc?
time-zone-offset-strings parseOffset
""")
link("runtime-semantics-parsetimezoneoffsetstring", "ValueDomain.DateAudit.Offset.Steps")
group("Runtime","""
getstringoption getStringOption
validatestringoption validateStringOption
string.prototype.normalize normalize
""")
group("Runtime.Sort","""
array.prototype.sort ArraySort
sortindexedproperties SortIndexedProperties
comparearrayelements compareArrayElements
array.prototype.tosorted ArrayToSorted
""")
group("Runtime","""
date dateConstructor
date.now dateNow
date.parse DateParse.parse
date.prototype.togmtstring installDate
date.prototype.constructor installDate
date.prototype installDate
properties-of-the-date-constructor installDate
properties-of-the-date-prototype-object installDate
constructor-properties-of-the-global-object-date globalConstructors
""")
group("Runtime","""
fixed-length-and-resizable-arraybuffer-objects allocateArrayBuffer
allocatearraybuffer allocateArrayBuffer
arraybuffercopyanddetach arrayBufferCopyAndDetach
detacharraybuffer detachArrayBuffer
clonearraybuffer cloneArrayBuffer
getarraybuffermaxbytelengthoption getArrayBufferMaxByteLengthOption
hostresizearraybuffer hostResizeArrayBuffer
arraybuffer-constructor arrayBufferConstructor
arraybuffer-length arrayBufferConstructor
arraybuffer.isview arrayBufferIsView
properties-of-the-arraybuffer-prototype-object arrayBufferProperties
get-arraybuffer.prototype.bytelength arrayBufferMethod
get-arraybuffer.prototype.detached arrayBufferMethod
get-arraybuffer.prototype.maxbytelength maxByteLengthValue
get-arraybuffer.prototype.resizable arrayBufferMethod
arraybuffer.prototype.resize resizeArrayBuffer
arraybuffer.prototype.slice sliceArrayBuffer
arraybuffer.prototype.transfer arrayBufferCopyAndDetach
arraybuffer.prototype.transfertofixedlength arrayBufferCopyAndDetach
properties-of-the-arraybuffer-instances BufferSlots
fixed-length-and-growable-sharedarraybuffer-objects allocateSharedArrayBuffer
allocatesharedarraybuffer Sharing.Allocation.draft
hostgrowsharedarraybuffer hostGrowSharedArrayBuffer
sharedarraybuffer-constructor arrayBufferConstructor
sharedarraybuffer-length arrayBufferConstructor
properties-of-the-sharedarraybuffer-prototype-object arrayBufferProperties
get-sharedarraybuffer.prototype.bytelength arrayBufferMethod
sharedarraybuffer.prototype.grow growSharedArrayBuffer
get-sharedarraybuffer.prototype.growable arrayBufferMethod
get-sharedarraybuffer.prototype.maxbytelength maxByteLengthValue
sharedarraybuffer.prototype.slice sliceArrayBuffer
properties-of-the-sharedarraybuffer-instances BufferSlots
""")
group("Runtime","""
typedarray-exotic-objects typedArrayBody
typedarray-preventextensions typedPrevent
typedarray-getownproperty typedOwn
typedarray-hasproperty typedHas
typedarray-defineownproperty typedDefine
typedarray-get typedGet
typedarray-set typedSet
typedarray-delete typedDelete
typedarray-ownpropertykeys typedOwnKeys
typedarray-with-buffer-witness-records TypedWitness
maketypedarraywithbufferwitnessrecord makeTypedArrayWithBufferWitnessRecord
typedarraycreate typedArrayCreate
typedarraybytelength TypedWitness.byteLength
typedarraylength TypedWitness.length
istypedarrayoutofbounds TypedWitness.outOfBounds
istypedarrayfixedlength isTypedArrayFixedLength
isvalidintegerindex isValidIntegerIndex
typedarraygetelement typedArrayGetElement
typedarraysetelement typedArraySetElement
%typedarray% typedArrayConstructor
typedarraycreatefromconstructor typedArrayCreateFromConstructor
typedarray-create-same-type typedArrayCreateSameType
validatetypedarray validateTypedArray
validatetypedarraybounds validateTypedArrayBounds
typedarrayelementsize typedArrayElementSize
typedarrayelementtype typedArrayElementType
typedarray typedArrayConstructor
allocatetypedarray allocateTypedArray
initializetypedarrayfromtypedarray initializeTypedArrayFromTypedArray
initializetypedarrayfromarraybuffer initializeTypedArrayFromArrayBuffer
initializetypedarrayfromelements initializeTypedArrayFromElements
allocatetypedarraybuffer allocateTypedArrayBuffer
""")
# This ID has no sec- prefix in the draft.
assert not rows["typedarray-species-create"]["lean"]
rows["typedarray-species-create"].update(review="linked",lean="Ecma262.Runtime.typedArraySpeciesCreate")
group("Runtime.TypedFn","""
%typedarray%.from fromSource
%typedarray%.of ofItems
%typedarray%.prototype.at getAt
get-%typedarray%.prototype.buffer buffer
get-%typedarray%.prototype.bytelength measure
get-%typedarray%.prototype.byteoffset measure
%typedarray%.prototype.copywithin copyWithin
%typedarray%.prototype.entries iter
%typedarray%.prototype.every quantify
%typedarray%.prototype.fill fill
%typedarray%.prototype.filter filter
%typedarray%.prototype.find find
%typedarray%.prototype.findindex find
%typedarray%.prototype.findlast find
%typedarray%.prototype.findlastindex find
%typedarray%.prototype.foreach forEach
%typedarray%.prototype.includes includes
%typedarray%.prototype.indexof indexOf
%typedarray%.prototype.join join
%typedarray%.prototype.keys iter
%typedarray%.prototype.lastindexof lastIndexOf
get-%typedarray%.prototype.length measure
%typedarray%.prototype.map map
%typedarray%.prototype.reduce reduce
%typedarray%.prototype.reduceright reduce
%typedarray%.prototype.reverse reverse
%typedarray%.prototype.set set
settypedarrayfromarraylike setFromArrayLike
settypedarrayfromtypedarray setFromTypedArray
%typedarray%.prototype.slice slice
%typedarray%.prototype.some quantify
%typedarray%.prototype.sort sort
%typedarray%.prototype.subarray subarray
%typedarray%.prototype.tolocalestring toLocaleString
%typedarray%.prototype.toreversed toReversed
%typedarray%.prototype.tosorted toSorted
%typedarray%.prototype.values iter
%typedarray%.prototype.with replaceAt
get-%typedarray%.prototype-%symbol.tostringtag% tag
comparetypedarrayelements compareTypedArrayElements
""")
group("Runtime","""
getoptionsobject getOptionsObject
getbooleanoption getBooleanOption
uint8array.frombase64 Uint8.staticBase64
uint8array.fromhex Uint8.staticHex
uint8array.prototype.setfrombase64 Uint8.setFromBase64
uint8array.prototype.setfromhex Uint8.setFromHex
uint8array.prototype.tobase64 Uint8.encodeBase64
uint8array.prototype.tohex Uint8.encodeHex
validateuint8array validateUint8Array
getuint8arraybytes getUint8ArrayBytes
setuint8arraybytes setUint8ArrayBytes
skipasciiwhitespace Uint8.skipAsciiWhitespace
decodefinalbase64chunk Uint8.decodeFinalBase64Chunk
decodefulllengthbase64chunk Uint8.decodeFullLengthBase64Chunk
frombase64 Uint8.fromBase64
fromhex Uint8.fromHex
dataview-with-buffer-witness-records DataViewWitness
makedataviewwithbufferwitnessrecord makeDataViewWithBufferWitnessRecord
getviewbytelength getViewByteLength
isviewoutofbounds DataViewWitness.outOfBounds
getviewvalue getViewValue
setviewvalue setViewValue
dataview-buffer-byteoffset-bytelength dataViewConstructor
get-dataview.prototype.buffer dataViewMethod
get-dataview.prototype.bytelength DataViewWitness.byteLength
get-dataview.prototype.byteoffset DataViewWitness.byteOffset
dataview.prototype.getbigint64 dataViewMethod
dataview.prototype.getbiguint64 dataViewMethod
dataview.prototype.getfloat16 dataViewMethod
dataview.prototype.getfloat32 dataViewMethod
dataview.prototype.getfloat64 dataViewMethod
dataview.prototype.getint8 dataViewMethod
dataview.prototype.getint16 dataViewMethod
dataview.prototype.getint32 dataViewMethod
dataview.prototype.getuint8 dataViewMethod
dataview.prototype.getuint16 dataViewMethod
dataview.prototype.getuint32 dataViewMethod
dataview.prototype.setbigint64 dataViewMethod
dataview.prototype.setbiguint64 dataViewMethod
dataview.prototype.setfloat16 dataViewMethod
dataview.prototype.setfloat32 dataViewMethod
dataview.prototype.setfloat64 dataViewMethod
dataview.prototype.setint8 dataViewMethod
dataview.prototype.setint16 dataViewMethod
dataview.prototype.setint32 dataViewMethod
dataview.prototype.setuint8 dataViewMethod
dataview.prototype.setuint16 dataViewMethod
dataview.prototype.setuint32 dataViewMethod
""")
group("Runtime","""
createbytedatablock createByteDataBlock
createsharedbytedatablock createSharedByteDataBlock
copydatablockbytes copyDataBlockBytes
arraybufferbytelength arrayBufferByteLength
isarraybufferviewoutofbounds isArrayBufferViewOutOfBounds
isdetachedbuffer BufferSlots.detached
isfixedlengtharraybuffer BufferSlots.fixed
issharedarraybuffer BufferSlots.isShared
isgrowablesharedarraybuffer BufferSlots.growable
getrawbytesfromsharedblock getRawBytesFromSharedBlock
getvaluefrombuffer getValueFromBuffer
setvalueinbuffer setValueInBuffer
getmodifysetvalueinbuffer getModifySetValueInBuffer
array.prototype.tolocalestring ArrayFn.toLocaleString
localizedlistseparator Realm.localizedListSeparator
properties-of-the-arraybuffer-constructor installArrayBuffer
arraybuffer.prototype installArrayBuffer
get-arraybuffer-%symbol.species% installArrayBuffer
arraybuffer.prototype.constructor installArrayBuffer
arraybuffer.prototype-%symbol.tostringtag% installArrayBuffer
properties-of-the-sharedarraybuffer-constructor installArrayBuffer
sharedarraybuffer.prototype installArrayBuffer
sharedarraybuffer-%symbol.species% installArrayBuffer
sharedarraybuffer.prototype.constructor installArrayBuffer
sharedarraybuffer.prototype-%symbol.tostringtag% installArrayBuffer
dataview-constructor installDataView
properties-of-the-dataview-constructor installDataView
properties-of-the-dataview-prototype-object installDataView
dataview.prototype installDataView
dataview.prototype.constructor installDataView
dataview.prototype-%symbol.tostringtag% installDataView
properties-of-dataview-instances DataViewSlots
%typedarray%-intrinsic-object installTypedArrays
properties-of-the-%typedarray%-intrinsic-object installTypedArrays
%typedarray%.prototype installTypedArrays
get-%typedarray%-%symbol.species% installTypedArrays
properties-of-the-%typedarrayprototype%-object installTypedArrays
%typedarray%.prototype.constructor installTypedArrays
%typedarray%.prototype.tostring installTypedArrays
%typedarray%.prototype-%symbol.iterator% installTypedArrays
typedarray-constructors installTypedConstructor
properties-of-the-typedarray-constructors installTypedConstructor
typedarray.bytes_per_element installTypedConstructor
typedarray.prototype installTypedConstructor
properties-of-typedarray-prototype-objects installTypedConstructor
typedarray.prototype.bytes_per_element installTypedConstructor
typedarray.prototype.constructor installTypedConstructor
properties-of-typedarray-instances TypedArraySlots
additional-properties-of-the-uint8array-constructor installTypedConstructor
additional-properties-of-the-uint8array-prototype-object installTypedConstructor
atomics setDefaultGlobalBindings
atomics-object installAtomics
atomics-%symbol.tostringtag% installAtomics
validateintegertypedarray validateIntegerTypedArray
validateatomicaccess validateAtomicAccess
validateatomicaccessonintegertypedarray validateAtomicAccessOnIntegerTypedArray
revalidateatomicaccess revalidateAtomicAccess
atomiccompareexchangeinsharedblock atomicCompareExchangeInSharedBlock
atomicreadmodifywrite atomicReadModifyWrite
atomics.add atomicArithmetic
atomics.and atomicBits
atomics.compareexchange atomicCompareExchange
atomics.exchange atomicMethod
atomics.islockfree isLockFree
atomics.load atomicLoad
atomics.or atomicBits
atomics.pause atomicMethod
atomics.store atomicStore
atomics.sub atomicArithmetic
atomics.xor atomicBits
""")
for ctor in ("arraybuffer","bigint64array","biguint64array","dataview","sharedarraybuffer","uint8array"):
    link("constructor-properties-of-the-global-object-"+ctor,"Runtime.globalConstructors")
for ctor in ("float16array","float32array","float64array","int8array","int16array","int32array",
             "uint8clampedarray","uint16array","uint32array"):
    link(ctor,"Runtime.globalConstructors")
group("Runtime","""
weakmap-constructor weakMapConstructor
weakmap-iterable weakMapConstructor
weakmap.prototype.delete weakMapMethod
weakmap.prototype.get weakMapMethod
weakmap.prototype.getorinsert weakMapMethod
weakmap.prototype.getorinsertcomputed weakMapMethod
weakmap.prototype.has weakMapMethod
weakmap.prototype.set weakMapMethod
properties-of-weakmap-instances weakMapConstructor
weakset-constructor weakSetConstructor
weakset-iterable weakSetConstructor
weakset.prototype.add weakSetMethod
weakset.prototype.delete weakSetMethod
weakset.prototype.has weakSetMethod
properties-of-weakset-instances weakSetConstructor
weak-ref-constructor weakRefConstructor
weak-ref-target weakRefConstructor
weak-ref.prototype.deref weakRefPrototypeDeref
weakrefderef weakRefDeref
properties-of-weak-ref-instances weakRefConstructor
finalization-registry-constructor finalizationRegistryConstructor
finalization-registry-cleanup-callback finalizationRegistryConstructor
finalization-registry.prototype.register finalizationRegister
finalization-registry.prototype.unregister finalizationUnregister
properties-of-finalization-registry-instances finalizationRegistryConstructor
""")
group("Runtime","""
SetterThatIgnoresPrototypeProperties IteratorConstructors.setter_iff
iterator iteratorConstructor
iterator.from IteratorFn.fromSource
%wrapforvaliditeratorprototype%.next IteratorFn.wrapNext
%wrapforvaliditeratorprototype%.return IteratorFn.wrapReturn
get-iterator.prototype.constructor iteratorEager
set-iterator.prototype.constructor iteratorEager
iterator.prototype.every IteratorFn.visit
iterator.prototype.find IteratorFn.visit
iterator.prototype.foreach IteratorFn.visit
iterator.prototype.includes IteratorFn.includes
iterator.prototype.join IteratorFn.join
iterator.prototype.reduce IteratorFn.reduce
iterator.prototype.some IteratorFn.visit
iterator.prototype.toarray IteratorFn.toArray
iterator.prototype-%symbol.dispose% IteratorFn.dispose
get-iterator.prototype-%symbol.tostringtag% iteratorEager
set-iterator.prototype-%symbol.tostringtag% iteratorEager
""")
group("Runtime.LazyFn","""
iterator.concat concat
iterator.prototype.chunks chunks
iterator.prototype.drop drop
iterator.prototype.filter filter
iterator.prototype.flatmap flatMap
iterator.prototype.map map
iterator.prototype.take take
iterator.prototype.windows windows
""")
group("Runtime","""
disposablestack disposableConstructor
disposablestack.prototype.adopt adoptResource
disposablestack.prototype.defer deferResource
disposablestack.prototype.dispose disposeStack
get-disposablestack.prototype.disposed disposableMethod
disposablestack.prototype.move moveStack
disposablestack.prototype.use useResource
properties-of-disposablestack-instances DisposableSlots
asyncdisposablestack disposableConstructor
asyncdisposablestack.prototype.adopt adoptResource
asyncdisposablestack.prototype.defer deferResource
asyncdisposablestack.prototype.disposeAsync disposeAsyncCall
get-asyncdisposablestack.prototype.disposed disposableMethod
asyncdisposablestack.prototype.move moveStack
asyncdisposablestack.prototype.use useResource
properties-of-asyncdisposablestack-instances DisposableSlots
""")
group("Runtime","""
weakref-invariants WeakModel.HostHooks.protected_across_agents
liveness WeakModel.Live
weakref-execution WeakModel.Sweep
host-cleanup-finalization-registry WeakModel.HostHooks.eventual_cleanup
clear-kept-objects clearKeptObjects
addtokeptobjects addToKeptObjects
cleanup-finalization-registry cleanupFinalizationRegistry
iterator-helper-objects IteratorConstructors.helper_fields
%iteratorhelperprototype%-object installIterator
%iteratorhelperprototype%.next iteratorHelper
%iteratorhelperprototype%.return iteratorHelper
%iteratorhelperprototype%-%symbol.tostringtag% installIterator
iterator-constructor IteratorConstructors.Installed.construct_iff
properties-of-the-iterator-constructor IteratorConstructors.sound
%wrapforvaliditeratorprototype%-object IteratorConstructors.wrapper_fields
iterator.prototype installIterator
iterator.zip Zip.start
iterator.zipkeyed Zip.start
%iterator.prototype%-object installIterator
iterator.prototype.constructor installIterator
iterator.prototype-%symbol.tostringtag% installIterator
iteratorzip Zip.step
createiteratorfromclosure createIteratorFromClosure
generatorvalidate generatorValidate
generatorresume generatorResume
generatorresumeabrupt generatorResumeAbrupt
generatoryield Command.yieldValue
""")
for ctor in ("weakmap","weakset","weak-ref","finalization-registry","iterator","disposablestack",
             "asyncdisposablestack"):
    link("constructor-properties-of-the-global-object-"+("weakref" if ctor=="weak-ref" else ctor),
         "Runtime.globalConstructors")
for ctor in ("weakmap","weakset","weak-ref","finalization-registry","disposablestack","asyncdisposablestack"):
    handler = "Runtime.installDisposableStack" if "disposablestack" in ctor else "Runtime.installWeak"
    for key in ("properties-of-the-"+ctor+"-constructor",ctor+".prototype",
                "properties-of-the-"+ctor+"-prototype-object",ctor+".prototype.constructor",
                ctor+".prototype-%symbol.tostringtag%"):
        link(key,handler)
    if "disposablestack" in ctor:
        link(ctor+"-constructor",handler)
        link(ctor+".prototype-%symbol."+("asyncdispose" if ctor.startswith("async") else "dispose")+"%",handler)
group("Runtime","""
promisecapability-records PromiseCapability
promisereaction-records PromiseReaction
createresolvingfunctions createResolvingFunctions
fulfillpromise fulfillPromise
newpromisecapability newPromiseCapability
ispromise isPromise
rejectpromise rejectPromise
triggerpromisereactions triggerPromiseReactions
promise-constructor promiseConstructor
promise-executor promiseConstructor
performpromisethen performPromiseThen
properties-of-promise-instances PromiseSlots
""")
group("Runtime","""
promise.reject PromiseFn.reject
promise.resolve PromiseFn.resolve
promise-resolve promiseResolve
promise.try PromiseFn.tryCall
promise.withResolvers PromiseFn.withResolvers
promise.prototype.catch PromiseFn.catchError
promise.prototype.finally PromiseFn.finallyDo
promise.prototype.then PromiseFn.thenDo
""")
group("Runtime","""
promise.all promiseCombine
getpromiseresolve getPromiseResolve
performpromiseall performPromiseAll
promise.allsettled promiseCombine
performpromiseallsettled performPromiseAllSettled
promise.any promiseCombine
performpromiseany performPromiseAny
promise.race promiseCombine
performpromiserace performPromiseRace
""")
group("Runtime","""
%asynciteratorprototype%-%symbol.asyncdispose% AsyncFn.dispose
%asynciteratorprototype%-%symbol.asynciterator% AsyncFn.identity
createasyncfromsynciterator createAsyncFromSyncIterator
%asyncfromsynciteratorprototype%.next AsyncFn.next
%asyncfromsynciteratorprototype%.return AsyncFn.returnValue
%asyncfromsynciteratorprototype%.throw AsyncFn.throwValue
asyncfromsynciteratorcontinuation asyncFromSyncIteratorContinuation
""")
group("Runtime","""
jobs JobSchedule.RunJobs
jobcallback-records JobCallback
hostmakejobcallback hostMakeJobCallback
hostcalljobcallback hostCallJobCallback
hostenqueuepromisejob JobSchedule.RunJobs.promise_origin
host-promise-rejection-tracker rejectionTracker
promise-jobs runPromiseJob
newpromisereactionjob runReaction
newpromiseresolvethenablejob runThenable
ifabruptrejectpromise ifAbruptRejectPromise
constructor-properties-of-the-global-object-promise globalConstructors
properties-of-the-promise-constructor installPromise
promise.prototype installPromise
get-promise-%symbol.species% installPromise
properties-of-the-promise-prototype-object installPromise
promise.prototype.constructor installPromise
promise.prototype-%symbol.tostringtag% installPromise
asynciteratorprototype IteratorConstructors.Installed.async
%asyncfromsynciteratorprototype%-object installAsyncIterator
properties-of-async-from-sync-iterator-instances createAsyncFromSyncIterator
array.fromasync arrayFromAsync
async-functions-abstract-operations-async-function-start asyncFunctionStart
asyncblockstart asyncBlockStart
""")
assert not rows["await"]["lean"]
rows["await"].update(review="linked",lean="Ecma262.Runtime.await")
group("Runtime","""
runtime-semantics-definemethod defineMethod
runtime-semantics-methoddefinitionevaluation methodDefinitionEvaluation
""")
group("Runtime","""
runtime-semantics-bindinginitialization Destructuring.production
initializeboundname initializeBoundName
destructuring-assignment-static-semantics-early-errors Destructuring.production
runtime-semantics-destructuringassignmentevaluation Destructuring.production
runtime-semantics-propertydestructuringassignmentevaluation Destructuring.properties
runtime-semantics-restdestructuringassignmentevaluation Destructuring.objectRest
runtime-semantics-iteratordestructuringassignmentevaluation Destructuring.iteratorElements
runtime-semantics-keyeddestructuringassignmentevaluation Destructuring.keyed
destructuring-binding-patterns-runtime-semantics-propertybindinginitialization Destructuring.properties
destructuring-binding-patterns-runtime-semantics-restbindinginitialization Destructuring.objectRest
runtime-semantics-keyedbindinginitialization Destructuring.keyed
""")
group("Grammar","""
static-semantics-tv tv
static-semantics-trv trv
static-semantics-template-early-errors validTemplate
static-semantics-templatestrings templateStrings
templatestring templateString
""")
group("Runtime","""
gettemplateobject LiteralBounds.getTemplateObject
runtime-semantics-substitutionevaluation substitutionEvaluation
template-literals-runtime-semantics-evaluation LiteralBounds.templateEvaluation
tagged-templates-runtime-semantics-evaluation LiteralBounds.taggedTemplate
""")
group("Runtime.LiteralObjects","""
static-semantics-propname propName
runtime-semantics-arrayaccumulation arrayAccumulation
array-initializer-runtime-semantics-evaluation arrayLiteral
static-semantics-iscomputedpropertykey isComputedPropertyKey
static-semantics-propertydefinitionnodes propertyDefinitionNodes
static-semantics-propertynamelist propertyNameList
object-initializer-runtime-semantics-evaluation objectLiteral
runtime-semantics-propertydefinitionevaluation propertyDefinitionEvaluation
""")
group("Runtime","""
async-function-constructor asyncFunctionConstructor
async-function-constructor-arguments asyncFunctionConstructor
""")
group("Runtime","""
method-definitions-static-semantics-early-errors ScriptSyntax.methodPiece
static-semantics-hasdirectsuper ScriptSyntax.hasDirectSuper
object-initializer-static-semantics-early-errors ScriptSyntax.translateBody
async-function-definitions-static-semantics-early-errors ScriptSyntax.functionPiece
runtime-semantics-instantiateasyncfunctiondeclaration instantiateOrdinaryFunctionDeclaration
runtime-semantics-instantiateasyncfunctionexpression instantiateOrdinaryFunctionExpression
runtime-semantics-evaluateasyncfunctionbody evaluateAsyncFunctionBody
async-function-definitions-runtime-semantics-evaluation ScriptSyntax.production
async-arrow-function-definitions-static-semantics-early-errors ScriptSyntax.functionPiece
static-semantics-asyncconcisebodycontainsusestrict ScriptSyntax.conciseBodyContainsUseStrict
runtime-semantics-evaluateasyncconcisebody evaluateAsyncFunctionBody
runtime-semantics-instantiateasyncarrowfunctionexpression instantiateArrowFunctionExpression
async-arrow-function-definitions-runtime-semantics-evaluation ScriptSyntax.functionPiece
async-function-constructor-properties installFunctionMethods
async-function-constructor-prototype installFunctionMethods
async-function-prototype-properties installFunctionMethods
async-function-prototype-properties-constructor installFunctionMethods
async-function-prototype-%symbol.tostringtag% installFunctionMethods
async-function-instances ordinaryFunctionCreate
async-function-instances-length expectedArgumentCount
async-function-instances-name setFunctionName
""")
group("Grammar","""
importedlocalnames importedLocalNames
modulerequest-record ModuleRequest
ModuleRequestsEqual moduleRequestsEqual
static-semantics-modulerequests moduleRequests
AllImportAttributesSupported allImportAttributesSupported
hostgetsupportedimportattributes hostGetSupportedImportAttributes
imports-static-semantics-early-errors importDeclarationSyntax
static-semantics-importentries importEntries
static-semantics-importentriesformodule importEntriesForModule
withclausetoattributes withClauseToAttributes
exports-static-semantics-early-errors checkLocalReferences
static-semantics-exportedbindings exportedBindings
static-semantics-exportednames exportedNames
static-semantics-exportentries exportEntries
static-semantics-exportentriesformodule exportEntriesForModule
static-semantics-referencedbindings referencedBindings
""")
group("Runtime","""
getexportednames GetExportedNames
resolveexport ResolveExport
smr-getexportednames GetExportedNames
smr-resolveexport ResolveExport
GetImportedModule getImportedModule
""")
group("RegExp","""
patterns-static-semantics-early-errors validPattern
countleftcapturingparenswithin countLeftCapturingParensWithin
countleftcapturingparensbefore countLeftCapturingParensBefore
mightbothparticipate mightBothParticipate
patterns-static-semantics-capturing-group-number capturingGroupNumber
patterns-static-semantics-is-character-class isCharacterClass
patterns-static-semantics-character-value characterValue
static-semantics-maycontainstrings mayContainStrings
groupspecifiersthatmatch groupSpecifiersThatMatch
static-semantics-capturinggroupname capturingGroupName
regexpidentifiercodepoints regExpIdentifierCodePoints
regexpidentifiercodepoint regExpIdentifierCodePoint
parsepattern ParsePattern
parsepattern-annexb PatternGrammar.success
patterns-static-semantics-early-errors-annexb validPatternNode
countleftcapturingparens-annexb isCapturingGroup
patterns-static-semantics-is-character-class-annexb isCharacterClass
patterns-static-semantics-character-value-annexb characterValue
""")
group("RegExp","""
runtime-semantics-iswordchar-abstract-operation isWordChar
runtime-semantics-canonicalize-ch canonicalize
compilecharacterclass compileCharacterClass
compiletocharset compileToCharSet
runtime-semantics-characterrange-abstract-operation characterRange
runtime-semantics-haseitherunicodeflag-abstract-operation hasEitherUnicodeFlag
wordcharacters wordCharacters
allcharacters allCharacters
maybesimplecasefolding maybeSimpleCaseFolding
charactercomplement characterComplement
compileclasssetstring compileClassSetString
compiletocharset-annexb compileToCharSet
runtime-semantics-characterrangeorunion-abstract-operation characterRangeOrUnion
""")
group("RegExp","""
runtime-semantics-unicodematchproperty-p unicodeMatchProperty
runtime-semantics-unicodematchpropertyvalue-p-v unicodeMatchPropertyValue
""")
group("RegExp","""
static-semantics-bodytext bodyText
static-semantics-flagtext flagText
primary-expression-regular-expression-literals-static-semantics-early-errors literalEarlyError
isvalidregularexpressionliteral isValidRegularExpressionLiteral
""")
group("Runtime","""
regexp.prototype-%symbol.match% regExpMatch
regexp-prototype-%symbol.matchall% regExpMatchAll
regexp.prototype-%symbol.replace% regExpReplace
regexp.prototype-%symbol.search% regExpSearch
regexp.prototype-%symbol.split% regExpSplit
createregexpstringiterator createRegExpStringIterator
%regexpstringiteratorprototype%.next regExpIteratorNext
""")
group("Runtime","""
getmatchstring getMatchString
getmatchindexpair getMatchIndexPair
makematchindicesindexpairarray makeMatchIndicesIndexPairArray
""")
group("RegExp","""
regexp.escape escape
encodeforregexpescape encodeForRegExpEscape
escaperegexppattern EscapePattern
""")
group("RegExp","""
regexp-records Record
pattern-notation Matcher
compilepattern compile
compilesubpattern compileSubpattern
runtime-semantics-repeatmatcher-abstract-operation repeatMatcher
emptymatcher emptyMatcher
matchtwoalternatives matchTwoAlternatives
matchsequence matchSequence
compileassertion compileAssertion
compilequantifier compileQuantifier
compilequantifierprefix compileQuantifierPrefix
compileatom compileAtom
runtime-semantics-charactersetmatcher-abstract-operation characterSetMatcher
backreference-matcher backreferenceMatcher
updatemodifiers updateModifiers
compilesubpattern-annexb compileSubpattern
compileassertion-annexb compileAssertion
compileatom-annexb compileAtom
advancestringindex advanceStringIndex
getstringindex getStringIndex
match-records MatchRecord
""")
group("Runtime","""
regular-expression-literals-runtime-semantics-evaluation LiteralBounds.regExpEvaluation
regexpcreate regExpCreate
regexpalloc regExpAlloc
regexpinitialize regExpInitialize
regexp-constructor regExpConstructor
regexp-pattern-flags regExpConstructor
properties-of-the-regexp-constructor installRegExp
regexp.prototype installRegExp
get-regexp-%symbol.species% installRegExp
properties-of-the-regexp-prototype-object installRegExp
regexp.prototype.constructor installRegExp
regexp.prototype.exec regExpExecMethod
get-regexp.prototype.dotAll regExpHasFlag
get-regexp.prototype.flags regExpFlags
regexphasflag regExpHasFlag
get-regexp.prototype.global regExpHasFlag
get-regexp.prototype.hasIndices regExpHasFlag
get-regexp.prototype.ignorecase regExpHasFlag
get-regexp.prototype.multiline regExpHasFlag
get-regexp.prototype.source regExpSource
get-regexp.prototype.sticky regExpHasFlag
regexp.prototype.test regExpTest
regexp.prototype.tostring regExpToString
get-regexp.prototype.unicode regExpHasFlag
get-regexp.prototype.unicodesets regExpHasFlag
regexpexec regExpExec
regexpbuiltinexec regExpBuiltinExec
properties-of-regexp-instances regExpInitialize
lastindex regExpAlloc
regexp-string-iterator-objects RegExpIterator
%regexpstringiteratorprototype%-object installRegExp
%regexpstringiteratorprototype%-%symbol.tostringtag% installRegExp
properties-of-regexp-string-iterator-instances RegExpIterator
regexp.prototype.compile regExpCompile
string.prototype.match stringPattern
string.prototype.matchall stringPattern
string.prototype.search stringPattern
""")
group("Grammar","""
automatic-semicolon-insertion ASI.Text
""")
group("Runtime","""
module-namespace-exotic-objects moduleNamespaceBody
module-namespace-exotic-objects-getprototypeof moduleNamespaceBody
module-namespace-exotic-objects-setprototypeof-v moduleNamespaceBody
module-namespace-exotic-objects-isextensible moduleNamespaceBody
module-namespace-exotic-objects-preventextensions moduleNamespaceBody
module-namespace-exotic-objects-getownproperty-p moduleNamespaceOwn
module-namespace-exotic-objects-defineownproperty-p-desc moduleNamespaceDefine
module-namespace-exotic-objects-hasproperty-p moduleNamespaceBody
module-namespace-exotic-objects-get-p-receiver moduleNamespaceGet
module-namespace-exotic-objects-set-p-v-receiver moduleNamespaceBody
module-namespace-exotic-objects-delete-p moduleNamespaceBody
module-namespace-exotic-objects-ownpropertykeys moduleNamespaceBody
modulenamespacecreate moduleNamespaceCreate
getmodulenamespace getModuleNamespace
module-namespace-objects moduleNamespaceCell
%symbol.tostringtag% moduleNamespaceCell
""")
group("Runtime","""
IncrementModuleAsyncEvaluationCount incrementModuleAsyncEvaluationCount
EvaluateModuleSync evaluateModuleSync
moduleevaluation evaluateCyclicModule
innermoduleevaluation innerModuleEvaluation
execute-async-module executeAsyncModule
gather-available-ancestors gatherAvailableAncestors
async-module-execution-fulfilled asyncModuleExecutionFulfilled
async-module-execution-rejected asyncModuleExecutionRejected
""")
group("Runtime","""
moduledeclarationlinking moduleLink
InnerModuleLinking innerModuleLinking
""")
group("Runtime","""
LoadRequestedModules loadRequestedModules
InnerModuleLoading innerModuleLoading
ContinueModuleLoading continueModuleLoading
smr-LoadRequestedModules syntheticLoadRequestedModules
FinishLoadingImportedModule finishLoadingImportedModule
""")
group("Runtime","""
parsemodule parseModule
abstract-module-records ModuleRecord
cyclic-module-records ModuleRecord
source-text-module-records parseModule
source-text-module-record-initialize-environment initializeModuleEnvironment
source-text-module-record-execute-module executeModule
module-semantics-static-semantics-early-errors ModuleBody.compile
module-semantics-runtime-semantics-evaluation ModuleBody.evaluation
exports-runtime-semantics-evaluation ModuleBody.item
synthetic-module-records ModuleCode
create-default-export-synthetic-module createDefaultExportSyntheticModule
parse-json-module parseJSONModule
setsyntheticmoduleexport setSyntheticModuleExport
smr-Link syntheticLink
smr-Evaluate syntheticEvaluate
""")
group("Grammar","""
static-semantics-containsduplicatelabels containsDuplicateLabels
static-semantics-containsundefinedbreaktarget containsUndefinedBreakTarget
static-semantics-containsundefinedcontinuetarget containsUndefinedContinueTarget
islabelledfunction isLabelledFunction
labelled-statements-static-semantics-early-errors validLabelsFor
labelled-function-declarations validLabelsFor
if-statement-static-semantics-early-errors validLabelsFor
do-while-statement-static-semantics-early-errors validLabelsFor
while-statement-static-semantics-early-errors validLabelsFor
""")
group("Grammar", """
static-semantics-contains containsSymbol
static-semantics-computedpropertycontains computedPropertyContains
strict-mode-code StrictMode.atPath
isstrict isStrict
""")
group("Grammar","""
static-semantics-boundnames BoundNames
static-semantics-declarationpart declarationPart
static-semantics-isconstantdeclaration isConstantDeclaration
static-semantics-isusingdeclaration isUsingDeclaration
static-semantics-isawaitusingdeclaration isAwaitUsingDeclaration
static-semantics-lexicallyscopeddeclarations lexicallyScopedDeclarations
static-semantics-toplevellexicallyscopeddeclarations topLevelLexicallyScopedDeclarations
""")
group("Runtime","""
escape-string legacyEscape
unescape-string legacyUnescape
string.prototype.substr LegacyString.substr
string.prototype.anchor legacyStringMethod
createhtml createHTML
string.prototype.big legacyStringMethod
string.prototype.blink legacyStringMethod
string.prototype.bold legacyStringMethod
string.prototype.fixed legacyStringMethod
string.prototype.fontcolor legacyStringMethod
string.prototype.fontsize legacyStringMethod
string.prototype.italics legacyStringMethod
string.prototype.link legacyStringMethod
string.prototype.small legacyStringMethod
string.prototype.strike legacyStringMethod
string.prototype.sub legacyStringMethod
string.prototype.sup legacyStringMethod
""")
group("Grammar","""
runtime-semantics-stringnumericvalue stringNumericValue
runtime-semantics-mv-for-stringintegerliteral stringIntegerMV
static-semantics-mv numericMV
""")
group("Grammar","""
generator-function-definitions-static-semantics-early-errors validGenerator
async-generator-function-definitions-static-semantics-early-errors validGenerator
""")
group("Runtime","""
debugger-statement-runtime-semantics-evaluation ScriptSyntax.production
""")
for key in ("String.prototype.trimleft", "String.prototype.trimright"):
    assert not rows[key]["lean"]
    rows[key].update(review="linked", lean="Ecma262.Runtime.installString")
link("static-semantics-lexicallydeclarednames", "Grammar.lexicallyDeclaredNames")
link("static-semantics-vardeclarednames", "Grammar.varDeclaredNames")
link("static-semantics-varscopeddeclarations", "Grammar.varScopedDeclarations")
link("static-semantics-toplevellexicallydeclarednames", "Grammar.topLevelLexicallyDeclaredNames")
link("static-semantics-toplevelvardeclarednames", "Grammar.topLevelVarDeclaredNames")
link("static-semantics-toplevelvarscopeddeclarations", "Grammar.topLevelVarScopedDeclarations")
group("Grammar","""
static-semantics-specialmethod specialMethod
class-definitions-static-semantics-early-errors validClassTail
static-semantics-classelementkind classElementKind
static-semantics-constructormethod constructorMethod
static-semantics-isstatic isStatic
static-semantics-nonconstructorelements nonConstructorElements
static-semantics-prototypepropertynamelist PrototypePropertyNameList
static-semantics-allprivateidentifiersvalid allPrivateIdentifiersValid
static-semantics-privateboundidentifiers privateBoundIdentifiers
""")
group("Runtime","""
import-call-runtime-semantics-evaluation evaluateImportCall
evaluate-import-call evaluateImportCall
ContinueDynamicImport continueDynamicImport
hostgetimportmetaproperties hostGetImportMetaProperties
hostfinalizeimportmeta hostFinalizeImportMeta
HostLoadImportedModule hostLoadImportedModule
""")
link("static-semantics-containsarguments", "Grammar.containsArguments")
group("Memory.Waiters","""
waiter-record Record
waiterlist-records WaiterList
getwaiterlist getWaiterList
entercriticalsection Step.enter
leavecriticalsection Step.leave
addwaiter Step.add
removewaiter Step.remove
removewaiters Step.removeMany
suspendthisagent Step
""")
group("Grammar", """
syntactic-grammar FullyRefines
grouping-operator-static-semantics-early-errors Supplemental.Failure
static-semantics-isdestructuring isDestructuring
""")
group("Runtime","""
agentsignifier agentSignifier
agentcansuspend agentCanSuspend
notifywaiter AtomicWait.notifyWaiter
enqueueresolveinagentjob AtomicWait.RunResolveInAgentJob
dowait doWait
enqueueatomicswaitasynctimeoutjob AtomicWait.enqueueAtomicsWaitAsyncTimeoutJob
atomics.notify atomicNotify
atomics.wait atomicWait
atomics.waitasync atomicWaitAsync
""")
group("Runtime","""
runtime-semantics-instantiategeneratordeclaration instantiateGeneratorDeclaration
runtime-semantics-instantiateasyncgeneratordeclaration instantiateGeneratorDeclaration
runtime-semantics-instantiategeneratorfunctionexpression instantiateGeneratorFunctionExpression
runtime-semantics-instantiateasyncgeneratorfunctionexpression instantiateGeneratorFunctionExpression
asyncgenerator-definitions-evaluation instantiateGeneratorFunctionExpression
generatorfunction generatorFunctionConstructor
asyncgeneratorfunction generatorFunctionConstructor
generatorfunction-instances createGeneratorClosure
generatorfunction-instances-length expectedArgumentCount
generatorfunction-instances-name setFunctionName
generatorfunction-instances-prototype setGeneratorPrototype
asyncgeneratorfunction-instances createGeneratorClosure
asyncgeneratorfunction-instance-length expectedArgumentCount
asyncgeneratorfunction-instance-name setFunctionName
asyncgeneratorfunction-instance-prototype setGeneratorPrototype
""")
group("Runtime","""
generator-function-definitions-runtime-semantics-evaluation evaluateYield
yield yieldOp
""")
group("Runtime","""
asyncgenerator-prototype-next asyncGeneratorMethod
asyncgenerator-prototype-return asyncGeneratorMethod
asyncgenerator-prototype-throw asyncGeneratorMethod
asyncgeneratorrequest-records GeneratorRequest
asyncgeneratorvalidate asyncGeneratorValidate
asyncgeneratorenqueue asyncGeneratorEnqueue
asyncgeneratorresume asyncGeneratorResume
asyncgeneratorawaitreturn asyncGeneratorAwaitReturn
asyncgeneratordrainqueue asyncGeneratorDrainQueue
""")
group("Runtime","""
classstaticblockdefinition-record-specification-type ClassStaticBlockDefinition
runtime-semantics-classfielddefinitionevaluation classFieldDefinitionEvaluation
runtime-semantics-classstaticblockdefinitionevaluation classStaticBlockDefinitionEvaluation
runtime-semantics-evaluateclassstaticblockbody evaluateClassStaticBlockBody
""")
group("Runtime","""
static-semantics-classelementevaluation classElementEvaluation
runtime-semantics-classdefinitionevaluation classDefinitionEvaluation
runtime-semantics-bindingclassdeclarationevaluation bindingClassDeclarationEvaluation
class-definitions-runtime-semantics-evaluation classExpression
""")
group("Runtime","""
runtime-semantics-evaluategeneratorbody evaluateGeneratorBody
runtime-semantics-evaluateasyncgeneratorbody evaluateGeneratorBody
generator-objects GeneratorSlots
properties-of-generator-instances GeneratorSlots
generatorstart generatorStart
getgeneratorkind Heap.generatorKind
generator.prototype.next generatorMethod
generator.prototype.return generatorMethod
generator.prototype.throw generatorMethod
asyncgenerator-objects GeneratorSlots
properties-of-asyncgenerator-intances GeneratorSlots
asyncgeneratorstart asyncGeneratorStart
asyncgeneratorcompletestep asyncGeneratorCompleteStep
asyncgeneratorunwrapyieldresumption asyncGeneratorUnwrapYieldResumption
asyncgeneratoryield asyncGeneratorYield
runsuspendedcontext Command.driveGenerator
runcallercontext Suspends
""")
link("generatorfunction-objects", "Runtime.installGeneratorFamily")
link("generatorfunction-constructor", "Runtime.GeneratorFunctions.Constructor.call_construct")
link("properties-of-the-generatorfunction-constructor", "Runtime.installGeneratorFamily")
link("generatorfunction.prototype", "Runtime.installGeneratorFamily")
link("properties-of-the-generatorfunction-prototype-object", "Runtime.installGeneratorFamily")
link("generatorfunction.prototype.constructor", "Runtime.installGeneratorFamily")
link("generatorfunction.prototype.prototype", "Runtime.installGeneratorFamily")
link("generatorfunction.prototype-%symbol.tostringtag%", "Runtime.installGeneratorFamily")
link("asyncgeneratorfunction-objects", "Runtime.installGeneratorFamily")
link("asyncgeneratorfunction-constructor", "Runtime.GeneratorFunctions.Constructor.call_construct")
link("properties-of-asyncgeneratorfunction", "Runtime.installGeneratorFamily")
link("asyncgeneratorfunction-prototype", "Runtime.installGeneratorFamily")
link("properties-of-asyncgeneratorfunction-prototype", "Runtime.installGeneratorFamily")
link("asyncgeneratorfunction-prototype-constructor", "Runtime.installGeneratorFamily")
link("asyncgeneratorfunction-prototype-prototype", "Runtime.installGeneratorFamily")
link("asyncgeneratorfunction-prototype-%symbol.tostringtag%", "Runtime.installGeneratorFamily")
link("properties-of-generator-prototype", "Runtime.installGeneratorFamily")
link("generator.prototype.constructor", "Runtime.installGeneratorFamily")
link("generator.prototype-%symbol.tostringtag%", "Runtime.installGeneratorFamily")
link("properties-of-asyncgenerator-prototype", "Runtime.installGeneratorFamily")
link("asyncgenerator-prototype-constructor", "Runtime.installGeneratorFamily")
link("asyncgenerator-prototype-%symbol.tostringtag%", "Runtime.installGeneratorFamily")
group("Runtime.LocaleFormat","""
number.prototype.tolocalestring number
bigint.prototype.tolocalestring bigint
date.prototype.tolocaledatestring date
date.prototype.tolocalestring date
date.prototype.tolocaletimestring date
""")
group("Runtime","""
string.prototype.localecompare localeCompare
string.prototype.tolocalelowercase toLocaleLowerCase
string.prototype.tolocaleuppercase toLocaleUpperCase
""")
group("Grammar", """
left-hand-side-expressions-static-semantics-early-errors validLeftHandSide
runtime-errors-for-function-call-assignment-targets ExpressionErrors.callTarget
""")
group("Runtime","""
block-level-function-declarations-web-legacy-compatibility-semantics LegacyFunctions.evaluate
functiondeclarations-in-ifstatement-statement-clauses ScriptSyntax.ifArm
""")
link("static-semantics-assignmenttargettype","Grammar.assignmentTargetType")
link("static-semantics-isidentifierref","Grammar.isIdentifierRef")
link("codepointstostring","UTF16.codePointsToString")
group("Runtime","""
createlistiteratorRecord createListIteratorRecord
parse-script parseScript
script-records ScriptRecord
initializers-in-forin-statement-heads ScriptSyntax.initializedForIn
runtime-semantics-loopevaluation ScriptSyntax.production
""")
group("Grammar", """
variablestatements-in-catch-blocks StatementErrors.checkCatch
""")
group("Memory","""
agents Agent
agent-clusters Clusters
forward-progress ForwardProgress
event-set CandidateExecution.eventSet
""")
group("Runtime.Invariants","""
invariants-of-the-essential-internal-methods essentialInvariants
ordinary-and-exotic-objects-behaviours ObjectBehaviors
ordinary-object-internal-methods-and-internal-slots ordinaryTransition
built-in-exotic-object-internal-methods-and-slots implementation
bound-function-exotic-objects boundFunction
array-exotic-objects arrayObject
string-exotic-objects stringObject
immutable-prototype-exotic-objects immutablePrototypeTransition
proxy-object-internal-methods-and-internal-slots proxyTransition
""")
group("Runtime","""
makebasicobject makeBasicObject
requireinternalslot requireInternalSlot
object-internal-methods-and-internal-slots Cell.hasInternalSlot
""")
group("Memory","""
agent-event-records AgentEventsRecord
chosen-value-records ChosenValueRecord
candidate-executions CandidateExecution
sharedatablockeventset CandidateExecution.sharedDataBlockEventSet
hosteventset CandidateExecution.hostEventSet
valid-executions ExecutionWitness
""")
group("Runtime.JobSchedule","""
hostenqueuegenericjob RunJobs.generic_in_owner
hostenqueuetimeoutjob RunJobs.timeout_in_owner
host-running-jobs RunJobs
""")
group("Grammar.SourceCode", """
types-of-source-code locate
strict-variant-of-ecmascript check
""")
link("non-ecmascript-functions","Runtime.ecmaDispatch")
group("Runtime.WeakModel","""
weakref-processing-model Sweep
weakref-host-hooks HostHooks
""")
group("Runtime","""
well-known-intrinsic-objects Intrinsic.get
code-realms Realm
value-properties-of-the-global-object installGlobalValues
function-properties-of-the-global-object Intrinsic.functions
constructor-properties-of-the-global-object globalConstructors
constructor-properties-of-the-global-object-regexp Intrinsic.RegExp
other-properties-of-the-global-object Intrinsic.others
additional-properties-of-the-global-object globalFunctions
""")
group("Runtime.Conventions","""
algorithm-conventions steps_iff
evaluation-order evaluation_order
algorithm-conventions-abstract-operations method_iff
algorithm-conventions-syntax-directed-operations syntaxDirected
runtime-semantics Evaluate
completion-ao completion
shorthands-for-unwrapping-completion-records question_iff
implicit-normal-completion ReturnForm.meaning
static-semantic-rules static_first
abstract-closure AbstractClosure.ValidAt
""")
link("parsing","Runtime.parse_syntax_total")
group("Runtime.Conformance","""
conformance Obligations
error-handling-and-language-extensions AtParseSite
forbidden-extensions ForbiddenExtensions
""")
group("Runtime","""
declarative-environment-records-getthisbinding BindingDomain.declarative_this
object-environment-records-getthisbinding BindingDomain.object_this
object-environment-records-createimmutablebinding-n-s BindingDomain.object_immutable
module-environment-records-deletebinding-n BindingDomain.module_delete
web-compat-host-make-job-callback JobCallback.browser_make
web-compat-host-ensure-can-add-private-field addPrivate
IsHTMLDDA-internal-slot WebCompatibility.HTMLDDA.behavior
additional-built-in-properties LegacyBuiltins
additional-properties-of-the-string.prototype-object installString
additional-properties-of-the-date.prototype-object installDate
additional-properties-of-the-regexp.prototype-object installRegExp
for-in-iterator-objects Enumeration.dispatch_iff
""")
link("object.prototype-legacy-accessor-methods","Runtime.Conformance.OptionalProperties.all_or_none")
group("Runtime.Interfaces","""
common-iteration-interfaces Provides
iterable-interface SyncIterable
iterator-interface SyncIterator
asynciterable-interface AsyncIterable
asynciterator-interface AsyncIterator
iteratorresult-interface IteratorResult
common-resource-management-interfaces DisposableOf
disposable-interface Disposable
asyncdisposable-interface AsyncDisposable
""")
group("Runtime.Identity","""
identity difference
ecmascript-language-types-symbol-type symbol_immutable
""")
link("object-type","Index.fast_path")
group("Runtime.StandardObjects","""
built-in-function-objects BuiltinSlots
ecmascript-standard-built-in-objects InitialState
function-instances FunctionInstance
""")
group("Grammar.ASI.Examples","""
asi-interesting-cases-in-statement-lists noInsertion
asi-cases-with-no-lineterminator-here notRestricted
""")
link("strict-mode-of-ecmascript","Runtime.AnnexC.accepted_at")
group("Runtime.Instances","""
properties-of-object-instances plain
properties-of-boolean-instances wrapper_roundtrip
properties-of-symbol-instances wrapper_roundtrip
properties-of-bigint-instances wrapper_roundtrip
properties-of-number-instances wrapper_roundtrip
properties-of-date-instances date_instance
properties-of-error-instances error_instance
properties-of-nativeerror-instances error_instance
properties-of-aggregate-error-instances error_construction
properties-of-suppressederror-instances error_construction
""")
group("Runtime.StringInstances","""
properties-of-string-instances created
properties-of-string-instances-length length_exact
""")
group("Runtime.ArrayInstances","""
properties-of-array-instances initial_properties
properties-of-array-instances-length above_elements
""")
group("Grammar.ASI.Examples","""
no-lineterminator-here noLineTerminator
examples-of-automatic-semicolon-insertion exampleCases
interesting-cases-of-automatic-semicolon-insertion interestingCases
no-lineterminator-here-automatic-semicolon-insertion-list optionalProductions
""")
group("Grammar.Notation","""
syntactic-and-lexical-grammars alphabet_rule
context-free-grammars ContextFree.language_iff
lexical-and-regexp-grammars lexical_and_regexp
runtime-grammars runtime_grammar
terminal-symbols standalone
nonterminal-symbols-and-productions alternative_iff
optional-symbols expand_iff
grammatical-parameters expansion_iff
one-of one_of_iff
empty empty_rules
lookahead-restrictions lookahead_iff
but-not identifier_iff
descriptive-phrases descriptive_phrase
""")
group("PropertyAttributes.Record","""
property-attributes complete_eq
""")
group("ValueDomain","""
ecmascript-data-types-and-values exhaustive
ecmascript-language-types-undefined-type undefinedCount
ecmascript-language-types-null-type nullCount
ecmascript-language-types-boolean-type booleanCount
numeric-types numeric_iff
""")
group("SpecificationTypes","""
enum-specification-type CompletionType.distinct
list-and-record-specification-type module_order
set-and-relation-specification-type Relation.happens_before
""")
group("Date","""
time-values-and-time-range time_values_and_range
""")
group("Runtime.ModuleExamples","""
example-cyclic-module-record-graphs checkAll
""")
group("ValueDomain.DateAudit.Format","""
date-time-string-format recognized
""")
group("ValueDomain.Real","""
mathematical-operations modulo_characterization
""")
group("Grammar.FormatControls","""
unicode-format-control-characters unicode_format_controls
""")
group("Runtime.DataBlocks","""
data-blocks local_iff
""")
group("Runtime.EnvironmentRecords","""
lexical-environment-and-environment-record-specification-types Chain
the-environment-record-type-hierarchy hierarchy
environment-record-operations allocation_iff
privateenvironment-record-operations private_iff
""")
group("Runtime.IdentifierReference","""
identifiers resolved
identifier-reference primary
""")
group("Grammar.IdentifierNames","""
identifier-names decoded_equality
""")
group("Runtime.SourceDecision.Blocks","""
block coverage
""")
group("Runtime.OperatorsAudit","""
postfix-increment-operator update_production
postfix-decrement-operator update_production
prefix-increment-operator update_production
prefix-decrement-operator update_production
delete-operator unary_production
void-operator unary_production
typeof-operator unary_production
unary-plus-operator unary_production
unary-minus-operator unary_production
bitwise-not-operator unary_production
logical-not-operator unary_production
addition-operator-plus binary_production
subtraction-operator-minus binary_production
left-shift-operator binary_production
signed-right-shift-operator binary_production
unsigned-right-shift-operator binary_production
""")
group("Runtime.SourceAgreement.Localization","""
literals-numeric-literals Numerals.numeric
literals-regular-expression-literals Lexical.Regexp.literal
""")
group("Memory.Execution","""
abstract-operations-for-the-memory-model Compose.unique
relations-of-candidate-executions chosen_byte
properties-of-valid-executions latest
""")
group("Runtime.Sharing","""
memory-model Valid
""")
group("Runtime.ComparisonAudit","""
relational-operators relational_rules
equality-operators equality_rules
""")
group("Runtime.OperatorsAudit","""
update-expressions update_rules
unary-operators unary_rules
exp-operator binary_rules
multiplicative-operators binary_rules
additive-operators binary_rules
bitwise-shift-operators binary_rules
binary-bitwise-operators binary_rules
""")
group("Runtime.LogicalAudit","""
binary-logical-operators binary_derivation
conditional-operator conditional_derivation
comma-operator binary_derivation
""")
group("Runtime.LoopAudit","""
do-while-statement parsed_do
while-statement parsed_while
for-statement parsed_for
""")
group("Runtime.DeclarationAudit","""
let-and-const-declarations lexical_evaluation
variable-statement variable_evaluation
""")
group("Runtime.TemplateAudit","""
template-literals untagged
tagged-templates tagged
""")
group("Runtime.OptionalAudit","""
optional-chains parse_evaluation
""")
group("Runtime.ArgumentAudit","""
argument-lists source
""")
group("Runtime.CallAudit","""
function-calls callExpr_correct
new-operator new_productions
""")
group("Runtime.DestructuringAudit","""
destructuring-assignment assignment_run
destructuring-binding-patterns parsed
""")
group("Runtime","""
switch-statement SwitchAudit.translated_execution
for-in-and-for-of-statements ForOfAudit.translated
""")
group("Runtime","""
if-statement IfAudit.parsed_execution
with-statement WithAudit.ecma
try-statement TryAudit.parsed_try
throw-statement TryAudit.parsed_throw
""")
group("Runtime","""
scripts GlobalAudit.evaluated
array-initializer ArrayLiteralAudit.source
object-initializer ObjectLiteralAudit.ecma
empty-statement SimpleAudit.text
expression-statement SimpleAudit.text
continue-statement SimpleAudit.text
break-statement SimpleAudit.text
return-statement SimpleAudit.text
debugger-statement SimpleAudit.text
labelled-statements LabelAudit.source
""")
group("Runtime","""
null-literals LiteralAudit.source_execution
boolean-literals LiteralAudit.source_execution
literals-string-literals LiteralAudit.source_execution
primary-expression-literals LiteralAudit.Description.execution
parameter-lists ParameterAudit.translated_text
""")
group("Runtime","""
ecmascript-language-statements-and-declarations StatementAudit.record
exports ExportAudit.source_success
""")
group("Runtime","""
imports ImportAudit.success
modules ExportAudit.parse_iff
function-definitions FunctionDefinitionAudit.translated
async-function-definitions FunctionDefinitionAudit.translated
generator-function-definitions GeneratorDefinitionAudit.Layout.translation
async-generator-function-definitions GeneratorDefinitionAudit.Layout.translation
class-definitions ClassAudit.ecmaDeclaration
async-arrow-function-definitions ArrowAudit.from_parse
""")
group("Runtime","""
source-text SourceAgreement.unique_source
assignment-operators AssignmentAudit.parse
method-definitions MethodDefinitionAudit.Definition.checked
iteration-statements SourceAgreement.Localization.Statements.Sites.iteration
""")
group("Runtime","""
primary-expression ExpressionCoverage.Primary.typed
left-hand-side-expressions ExpressionCoverage.Left.typed
""")
group("Runtime","""
properties-of-map-instances CollectionInstances.initial_shape
properties-of-set-instances CollectionInstances.initial_shape
""")
for kind in ["eval","range","reference","syntax","type","uri"]:
    link("native-error-types-used-in-this-standard-"+kind+"error","Runtime.NativeErrors.Kind.constructor")
group("Runtime","""
function-defining-expressions ExpressionCoverage.Defining.translation
arraybuffer-notation AtomicModification.modification
""")
group("StringNumericAudit","""
tonumber-applied-to-the-string-type number_iff_spelling
stringintegerliteral-grammar integer_iff_spelling
""")
group("Runtime","""
conformance-normative-optional OptionalFeatures.catalog
conformance-legacy OptionalFeatures.legacy
conformance-legacy-normative-optional OptionalFeatures.collective
host-defined-fields-summary HostLayer.Fields.represent
host-defined-objects-summary HostLayer.initialize_iff
""")
group("Grammar","""
white-space TriviaAudit.whitespace
line-terminators TriviaAudit.line
comments TriviaAudit.multi_asi
hashbang TriviaAudit.hash_goal
tokens TokenAudit.scan_category
names-and-keywords TokenAudit.all_roles
keywords-and-reserved-words TokenAudit.reserved_partition
punctuators TokenAudit.punctuator_iff
""")
group("","""
template-literal-lexical-components Grammar.TemplateAudit.agreement
patterns RegExp.PatternSyntaxAudit.aligned
regular-expressions-patterns RegExp.PatternSyntaxAudit.Unicode.parse_iff
host-internal-methods-of-exotic-objects Runtime.HostLayer.Exotic.Routed.table_iff
host-built-in-objects-and-methods Runtime.HostLayer.Builtins.Live.call
shared-memory-guidelines Runtime.MemoryStability.Adjacent.valid
""")
group("Runtime.HostLayer","""
hosts-and-implementations signatures_iff
host-hooks-summary Hook
""")
group("Grammar","""
html-like-comments HTMLComments.line_before
""")
for name in ["object", "function", "boolean", "symbol"]:
    link(name + "-constructor", "Runtime.FundamentalConstructors.Installed.construct")
link("properties-of-the-object-prototype-object", "Runtime.FundamentalConstructors.Prototypes.object_methods")
link("properties-of-the-object-constructor", "Runtime.FundamentalConstructors.Properties")
for key in ["error-constructor", "nativeerror-constructors", "aggregate-error-constructor",
            "suppressederror-constructor", "properties-of-the-error-constructor",
            "properties-of-the-nativeerror-constructors", "properties-of-the-aggregate-error-constructors",
            "properties-of-the-suppressederror-constructor", "properties-of-the-error-prototype-object",
            "properties-of-the-nativeerror-prototype-objects", "properties-of-the-aggregate-error-prototype-objects",
            "properties-of-the-suppressederror-prototype-object"]:
    link(key, "Runtime.ErrorFamilies.certified")
link("nativeerror-object-structure", "Runtime.ErrorFamilies.native_uniform")
for name in ["number", "bigint", "date", "string", "array"]:
    link(name + "-constructor", "Runtime.StandardConstructors.Installed.constructed")
for name in ["map", "set", "proxy"]:
    link(name + "-constructor", "Runtime.CollectionConstructors.Live.construct")
    link("properties-of-the-" + name + "-constructor", "Runtime.CollectionConstructors.resolve")
for name in ["map", "set", "weakmap", "weakset"]:
    link(name + "-objects", "CollectionCost.Obligations")
for key in ["grammar-summary", "lexical-grammar", "expressions", "statements",
            "functions-and-classes", "scripts-and-modules"]:
    link(key, "Grammar.Summary.correspondence")
for key in ["number-conversions", "time-zone-offset-string-format", "regular-expressions"]:
    link(key, "Grammar.Summary.RuntimePart.forests")
link("weak-ref-objects", "Runtime.WeakConstructors.ref_and_deref")
link("finalization-registry-objects", "Runtime.WeakConstructors.registry_and_register")
link("array-iterator-objects", "Runtime.ContainerIterators.Array.create")
for key in ["map-iterator-objects", "set-iterator-objects"]:
    link(key, "Runtime.ContainerIterators.Mode.public_step")
link("promise-objects", "Runtime.PromiseAudit.States.standard_then")
link("string-iterator-objects", "Runtime.StringIterators.installed")
for key in ["disposablestack-objects", "asyncdisposablestack-objects"]:
    link(key, "Runtime.StackConstructors.History.states")
link("typedarray-objects", "Runtime.TypedConstructors.Installed")
link("uint8array", "Runtime.Uint8Audit.Installed")
link("async-function-objects", "Runtime.AsyncFunctionAudit.Constructor.normal")
link("async-from-sync-iterator-objects", "Runtime.AsyncFromSyncAudit.fallback")
link("pattern-semantics", "Runtime.PatternAudit.constructor")
link("proxy-objects", "Runtime.ProxyAudit.sound")
group("Runtime", """
function-objects DynamicCoverage.constructor_iff
symbol-objects SymbolAudit.Installed
number-objects NumberAudit.Installed
bigint-objects BigIntAudit.Installed
date-objects DateAudit.Installed
string-objects StringAudit.Record
array-objects ArrayInstances.define_preserves
abstract-operations-for-atomics AtomicsAudit.Installed.async_clock
resource-management DisposalAudit.repeated
""")
for r in rows.values():
    if r["grammar_blocks"] and not r["lean"]:
        r.update(review="grammar only", lean="Ecma262.Grammar.productions")
buf=io.StringIO()
writer=csv.DictWriter(buf,fieldnames=next(iter(rows.values())).keys(),delimiter="\t",lineterminator="\n")
writer.writeheader()
writer.writerows(rows.values())
path=root/"clauses.tsv"
if "--check" in sys.argv:
    if path.read_text()!=buf.getvalue():sys.exit("Stale clause index")
else:path.write_text(buf.getvalue())
print(len(rows),"clauses and annex entries,",sum(r["alg_blocks"] for r in rows.values()),"algorithm blocks")
for status in ("open","grammar only","linked"):
    print(status,sum(r["review"]==status for r in rows.values()))
