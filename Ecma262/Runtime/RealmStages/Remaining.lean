module

public import Ecma262.Runtime.RealmStages.Arrays

@[expose] public section

namespace Ecma262.Runtime.RealmStages
open Segment
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def regExpPart (r : Realm) (extra : LegacyBuiltins := {}) : Segment r Unit := do
  let ctor := r.regExpConstructor
  let p := r.regExpProto
  let iter := r.regExpStringIteratorProto
  named r ctor .regExpCtor r.functionProto 2 (lit "RegExp")
  intrinsic r p {base := Ordinary.create (some r.objectProto)}
  methods r ctor [(lit "escape",1,.regExpMethod .escape)]
  put r ctor (key "prototype") (.object p) false false
  accessor r ctor (.sym r.speciesSymbol) (lit "[Symbol.species]") .species
  if r.browser || extra.compile then methods r p [(lit "compile",2,.regExpMethod .compile)]
  put r p (key "constructor") (.object ctor)
  accessor r p (key "dotAll") (lit "dotAll") (.regExpMethod (.hasFlag 115))
  methods r p [(lit "exec",1,.regExpMethod .exec)]
  accessor r p (key "flags") (lit "flags") (.regExpMethod .flags)
  for (name,u) in [(lit "global",103),(lit "hasIndices",100),(lit "ignoreCase",105),
                    (lit "multiline",109)] do
    accessor r p (.str name) name (.regExpMethod (.hasFlag u))
  accessor r p (key "source") (lit "source") (.regExpMethod .source)
  accessor r p (key "sticky") (lit "sticky") (.regExpMethod (.hasFlag 121))
  methods r p [(lit "test",1,.regExpMethod .test),(lit "toString",0,.regExpMethod .toString)]
  accessor r p (key "unicode") (lit "unicode") (.regExpMethod (.hasFlag 117))
  accessor r p (key "unicodeSets") (lit "unicodeSets") (.regExpMethod (.hasFlag 118))
  for (symbol,name,len,op) in [
      (r.matchSymbol,lit "[Symbol.match]",1,RegExpMethod.matchOne),
      (r.matchAllSymbol,lit "[Symbol.matchAll]",1,.matchAll),
      (r.replaceSymbol,lit "[Symbol.replace]",2,.replace),
      (r.searchSymbol,lit "[Symbol.search]",1,.search),
      (r.splitSymbol,lit "[Symbol.split]",2,.split)] do
    let fn ← make r (.regExpMethod op) len name
    put r p (.sym symbol) (.object fn)
  intrinsic r iter {base := Ordinary.create (some r.iteratorProto)}
  methods r iter [(lit "next",0,.regExpMethod .iteratorNext)]
  tag r iter (lit "RegExp String Iterator")

theorem regExpPart_eq (r : Realm) (extra : LegacyBuiltins) :
    (regExpPart r extra).program = installRegExp r extra := by
  project_installer [regExpPart,installRegExp]

def stringPart (r : Realm) (extra : LegacyBuiltins := {}) : Segment r Unit := do
  let p := r.stringProto
  let len : Property := ⟨.data (.number Number.zero) false,false,false⟩
  let base := (Ordinary.create (some r.objectProto)).put lengthKey len
  intrinsic r p {base,flavor := .string JSString.empty}
  named r r.stringConstructor .stringCtor r.functionProto 1 (lit "String")
  for op in StringStatic.all do
    if op == .raw then put r r.stringConstructor (key "prototype") (.object p) false false
    methods r r.stringConstructor [(op.name,op.arity,.stringStatic op)]
  for op in StringMethod.all do
    if op == .padEnd then
      methods r p [(lit "localeCompare",1,.localeCompare),(lit "match",1,.stringPattern .matchOne),
        (lit "matchAll",1,.stringPattern .matchAll),(lit "normalize",0,.normalize)]
    if op == .slice then methods r p [(lit "search",1,.stringPattern .search)]
    if op == .toString then
      methods r p [(lit "toLocaleLowerCase",0,.localeLower),(lit "toLocaleUpperCase",0,.localeUpper),
                          (lit "toLowerCase",0,.stringLower)]
    if op == .toWellFormed then methods r p [(lit "toUpperCase",0,.stringUpper)]
    if op == .endsWith then put r p (key "constructor") (.object r.stringConstructor)
    let method ← make r (.stringMethod op) op.arity op.name
    put r p (.str op.name) (.object method)
    if (r.browser || extra.trimRight) && op == .trimEnd then put r p (key "trimRight") (.object method)
    if (r.browser || extra.trimLeft) && op == .trimStart then put r p (key "trimLeft") (.object method)
  for op in LegacyStringMethod.all do
    if r.browser || extra.strings op then
      methods r p [(op.name,op.arity,.legacyString op)]
  let iter ← make r .stringIter 0 (lit "[Symbol.iterator]")
  put r p (.sym r.iteratorSymbol) (.object iter)
  methods r r.stringIteratorProto [(lit "next",0,.stringNext)]
  tag r r.stringIteratorProto (lit "String Iterator")

theorem stringPart_eq (r : Realm) (extra : LegacyBuiltins) :
    (stringPart r extra).program = installString r extra := by
  project_installer [stringPart,installString,key]

def jsonPart (r : Realm) : Segment r Unit := do
  methods r r.jsonObject [
    (lit "isRawJSON",1,.jsonIsRaw),(lit "parse",2,.jsonParse),(lit "rawJSON",1,.jsonRaw),(lit "stringify",3,.jsonStringify)]
  tag r r.jsonObject (lit "JSON")

theorem jsonPart_eq (r : Realm) :
    (jsonPart r).program = installJSON r := by
  project_installer [jsonPart,installJSON]

def booleanPart (r : Realm) : Segment r Unit := do
  let ctor := r.booleanConstructor
  let p := r.booleanProto
  named r ctor .booleanCtor r.functionProto 1 (lit "Boolean")
  intrinsic r p {base := Ordinary.create (some r.objectProto),
                                  primitive := some (.boolean false)}
  put r ctor (key "prototype") (.object p) false false
  put r p (key "constructor") (.object ctor)
  methods r p [(lit "toString",0,.booleanString),(lit "valueOf",0,.booleanValue)]

theorem booleanPart_eq (r : Realm) :
    (booleanPart r).program = installBoolean r := by
  project_installer [booleanPart,installBoolean]

def symbolPart (r : Realm) : Segment r Unit := do
  let ctor := r.symbolConstructor
  let p := r.symbolProto
  named r ctor .symbolCtor r.functionProto 0 (lit "Symbol")
  intrinsic r p {base := Ordinary.create (some r.objectProto)}
  for (name,s,_) in wellKnownSymbols r do
    if name == lit "hasInstance" then methods r ctor [(lit "for",1,.symbolFor)]
    if name == lit "match" then methods r ctor [(lit "keyFor",1,.symbolKeyFor)]
    if name == lit "replace" then put r ctor (key "prototype") (.object p) false false
    put r ctor (.str name) (.symbol s) false false
  put r p (key "constructor") (.object ctor)
  accessor r p (key "description") (lit "description") .symbolDescription
  methods r p [(lit "toString",0,.symbolString),(lit "valueOf",0,.symbolValue)]
  let conv ← make r .symbolValue 1 (lit "[Symbol.toPrimitive]")
  put r p (.sym r.options.toPrimitiveSymbol) (.object conv) false true
  tag r p (lit "Symbol")

theorem symbolPart_eq (r : Realm) :
    (symbolPart r).program = installSymbol r := by
  project_installer [symbolPart,installSymbol,key]

def numberPart (r : Realm) : Segment r Unit := do
  let ctor := r.numberConstructor
  let p := r.numberProto
  named r ctor .numberCtor r.functionProto 1 (lit "Number")
  intrinsic r p {base := Ordinary.create (some r.objectProto),
                                  primitive := some (.number Number.zero)}
  for (name,v) in numberConstants do
    if name == lit "MAX_SAFE_INTEGER" then
      methods r ctor [(lit "isFinite",1,.numberIsFinite),(lit "isInteger",1,.numberIsInteger),
                             (lit "isNaN",1,.numberIsNaN),(lit "isSafeInteger",1,.numberIsSafe)]
    if name == lit "POSITIVE_INFINITY" then
      put r ctor (key "parseFloat") (.object (r.globalFunction .parseFloat))
      put r ctor (key "parseInt") (.object (r.globalFunction .parseInt))
    put r ctor (.str name) (.number v) false false
  put r ctor (key "prototype") (.object p) false false
  put r p (key "constructor") (.object ctor)
  methods r p [(lit "toExponential",1,.numberExponential),(lit "toFixed",1,.numberFixed),
                      (lit "toLocaleString",0,.localeFormat .number),
                      (lit "toPrecision",1,.numberPrecision),(lit "toString",1,.numberString),
                      (lit "valueOf",0,.numberValue)]

theorem numberPart_eq (r : Realm) :
    (numberPart r).program = installNumber r := by
  project_installer [numberPart,installNumber]

def bigIntPart (r : Realm) : Segment r Unit := do
  let ctor := r.bigintConstructor
  let p := r.bigintProto
  named r ctor .bigintCtor r.functionProto 1 (lit "BigInt")
  intrinsic r p {base := Ordinary.create (some r.objectProto)}
  methods r ctor [(lit "asIntN",2,.bigintAsIntN),(lit "asUintN",2,.bigintAsUintN)]
  put r ctor (key "prototype") (.object p) false false
  put r p (key "constructor") (.object ctor)
  methods r p [(lit "toLocaleString",0,.localeFormat .bigint),(lit "toString",0,.bigintString),(lit "valueOf",0,.bigintValue)]
  tag r p (lit "BigInt")

theorem bigIntPart_eq (r : Realm) :
    (bigIntPart r).program = installBigInt r := by
  project_installer [bigIntPart,installBigInt]

def mathPart (r : Realm) : Segment r Unit := do
  let m := r.mathObject
  intrinsic r m {base := Ordinary.create (some r.objectProto)}
  for (name,n) in mathConstants do put r m (.str name) (.number n) false false
  tag r m (lit "Math")
  for (name,len,op) in mathMethodsBeforeRandom do methods r m [(name,len,.math op)]
  methods r m [(lit "random",0,.mathRandom)]
  for (name,len,op) in mathMethodsAfterRandom do methods r m [(name,len,.math op)]

theorem mathPart_eq (r : Realm) :
    (mathPart r).program = installMath r := by
  project_installer [mathPart,installMath]

def datePart (r : Realm) (legacy : Bool) (extra : LegacyBuiltins := {}) : Segment r Unit := do
  let p := r.dateProto
  let ctor := r.dateConstructor
  named r ctor .dateCtor r.functionProto 7 (lit "Date")
  intrinsic r p {base := Ordinary.create (some r.objectProto)}
  methods r ctor [(lit "now",0,.dateNow),(lit "parse",1,.dateParse)]
  put r ctor (key "prototype") (.object p) false false
  methods r ctor [(lit "UTC",7,.dateUTC)]
  put r p (key "constructor") (.object ctor)
  for (name,len,op) in dateMethods do
    let f ← make r (.date op) len name
    put r p (.str name) (.object f)
    if (legacy || extra.toGMTString) && op == .toUTCString then put r p (key "toGMTString") (.object f)
  for (name,len,op) in LocaleFormat.dateMethods do
    methods r p [(name,len,.localeFormat op)]
  let selected := legacyDateMethods.filter fun (_,_,op) =>
    legacy || (if op == .getYear then extra.getYear else extra.setYear)
  for (name,len,op) in localDateMethods ++ selected do
    methods r p [(name,len,.localDate op)]
  let conv ← make r (.date .toPrimitive) 1 (lit "[Symbol.toPrimitive]")
  put r p (.sym r.options.toPrimitiveSymbol) (.object conv) false true

theorem datePart_eq (r : Realm) (legacy : Bool) (extra : LegacyBuiltins) :
    (datePart r legacy extra).program = installDate r legacy extra := by
  project_installer [datePart,installDate,key]

/-- Both accessor identities of each restricted property refer to the
already allocated throwing function. No new methods are created here. -/
def restrictedPart (r : Realm) (k : Key) : Segment r Unit where
  program := definePropertyOrThrow r.functionProto k
    ⟨.accessor (some (some r.throwTypeError)) (some (some r.throwTypeError)),some false,some true⟩
  search := fun s =>
    (s.setAccessor r.functionProto k r.throwTypeError (some r.throwTypeError)).map ((),·)
  sound := by
    intro s t a clear ok
    cases e : s.setAccessor r.functionProto k r.throwTypeError (some r.throwTypeError) with
    | none => rw [e] at ok; contradiction
    | some u =>
      rw [e] at ok
      cases ok
      exact ⟨clear.accessorWrite _ _ _ _ e,set_accessor_sound r _ _ _ _ _ _ e⟩

def remaining (r : Realm) (legacyDate : Bool) (extra : LegacyBuiltins) : Segment r Unit := do
  arrayPart r
  arrayBufferPart r false
  arrayBufferPart r true
  typedArraysPart r
  dataViewPart r
  atomicsPart r
  regExpPart r extra
  stringPart r extra
  jsonPart r
  named r r.evalFunction .eval r.functionProto 1 (lit "eval")
  for (name,len,op) in globalFunctions r.browser extra do
    named r (r.globalFunction op) (.globalFn op) r.functionProto len name
  booleanPart r
  symbolPart r
  numberPart r
  bigIntPart r
  mathPart r
  datePart r (r.browser || legacyDate) extra
  restrictedPart r (key "caller")
  restrictedPart r (key "arguments")

theorem remaining_eq (r : Realm) (ld : Bool) (extra : LegacyBuiltins) :
    (remaining r ld extra).program = afterCollections r ld extra := by
  project_installer [remaining,afterCollections,arrayPart_eq,arrayBufferPart_eq,typedArraysPart_eq,
    dataViewPart_eq,atomicsPart_eq,regExpPart_eq,stringPart_eq,jsonPart_eq,booleanPart_eq,
    symbolPart_eq,numberPart_eq,bigIntPart_eq,mathPart_eq,datePart_eq,addRestrictedFunctionProperties]
  rfl

end Ecma262.Runtime.RealmStages
