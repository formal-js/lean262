import Ecma262.Runtime.Runner.Series.Realms
import Ecma262.Runtime.Runner.RecordJobs.Report
import Ecma262.Runtime.Runner.Series.Unsettled
import Ecma262.Runtime.Runner.Series.ModuleNegative
import Ecma262.Runtime.Runner.Series.AsyncModule
import Ecma262.Runtime.Runner.Series.Async
import Ecma262.Runtime.Runner.Series.AsyncUnsettled
import Ecma262.Runtime.Runner.Series.Negative
import Ecma262.Runtime.ClassEarlyAudit.Initializers
import Ecma262.Runtime.ArrowAudit.Initializers
import Ecma262.Runtime.SourceAgreement.Theorem
import Ecma262.Runtime.Runner.Waiters.Modules
import Ecma262.Runtime.SourceDecision
import Ecma262.Runtime.ModuleExamples
import Ecma262.Runtime.Runner.Modules
import Ecma262.Runtime.Runner.Frontend
import Ecma262.Runtime.Runner.Script
import Ecma262.Grammar.JSONReader
import Ecma262.Runtime.Runner.Jobs

/- A concrete non-browser UTC host for exercising the execution search.
Float is confined to implementation-approximated library requests. -/
open Ecma262 Ecma262.Runtime
namespace TestHost

def asFloat (x : Number) : Float :=
  Float.ofBits (UInt64.ofNat (Buffer.Format.encode .binary64 canonicalNaN 0 x))

def asNumber (x : Float) : Number := Buffer.Format.decode .binary64 x.toBits.toNat

def unary (op : Math.Unary) (x : Float) : Float :=
  match op with
  | .acos => x.acos | .acosh => x.acosh | .asin => x.asin | .asinh => x.asinh
  | .atan => x.atan | .atanh => x.atanh | .cbrt => x.cbrt | .cos => x.cos
  | .cosh => x.cosh | .exp => x.exp | .log => x.log | .log2 => x.log2
  | .log10 => x.log10 | .sin => x.sin | .sinh => x.sinh | .tan => x.tan | .tanh => x.tanh
  | .expm1 =>
    if x.abs > 0.5 then x.exp - 1 else
    let u := x.exp
    if u == 1 then x else (u - 1) * (x / u.log)
  | .log1p =>
    let u := x + 1
    if u == 1 then x else u.log * (x / (u - 1))

def hypot (ns : List Number) : Number :=
  let r := ns.foldl (fun total n => match n with
    | .finite _ m => total + Number.ticks m ^ 2
    | _ => total) 0
  let step := 2^(r.sqrt.log2 - 52)
  let q := r.sqrt / step
  let mid := ((2*q+1)*step)^2
  let up := 4*r > mid ∨ (4*r = mid ∧ q%2 = 1)
  Number.roundTicks false ((if up then q+1 else q) * step) 1 (by decide)

def candidate : MathInput → Number
  | .unary op n => asNumber (unary op (asFloat n))
  | .atan2 y x => asNumber (Float.atan2 (asFloat y) (asFloat x))
  | .hypot ns => hypot ns

def within (a : MathInput) (n : Number) : Decidable (a.allowed n) := by
  cases a with
  | unary op => cases op <;> unfold MathInput.allowed <;> dsimp <;> infer_instance
  | _ => unfold MathInput.allowed; dsimp; infer_instance

theorem origin (a : MathInput) : a.allowed Number.zero := by
  cases a with
  | unary op => cases op <;> change _ <;> unfold MathInput.allowed <;> dsimp <;> decide +kernel
  | _ => unfold MathInput.allowed <;> dsimp <;> decide +kernel

def checked (a : MathInput) : {n : Number // a.allowed n} :=
  let x := candidate a
  letI := within a x
  if h : a.allowed x then ⟨x,h⟩ else ⟨_,origin a⟩

def date (style : LocaleDateStyle) : LocaleDateInput → JSString
  | .invalid _ => lit "Invalid Date"
  | .instant _ ms .. =>
    let p := LocalDateFn.parts ms
    let units := match style with
      | .date => DateFn.dateString p
      | .time => DateFn.timeFields p
      | .dateTime => DateFn.dateString p ++ [32] ++ DateFn.timeFields p
    (Grammar.fromUnits units).getD (lit "Invalid Date")

def policies : RealmLayout.Policies where
  web := ⟨false,fun _ => false⟩
  roundUp := fun _ _ => false
  localeFormatPolicy := {date}
  mathPolicy := ⟨fun a _ _ => (checked a).val,fun a _ _ => (checked a).property⟩
  power := fun b e => asNumber (Float.pow (asFloat b) (asFloat e))


def realm := RealmLayout.realm policies
def host : Host := Runner.isolatedHost policies.agentSignifier policies.agentCanSuspend
abbrev Init := Runner.Search (Runs (Runner.dispatch realm host) Runner.empty
  (initializeHostDefinedRealm realm {}))

def iterators (init : Init) : IO Unit := do
  let items := [Value.number (Number.ofInt 10),.boolean true,.string (lit "foo"),.null]
  let test : Program (List Value) := do
    let it ← createListIteratorRecord realm items
    it.toList realm
  match Runner.follow init 20000 (fun _ => test) (Runner.frames realm host) with
  | .ok ⟨_,.ok xs,_,_⟩ =>
    unless xs = items do throw (IO.userError "Changing values during iteration")
    IO.println s!"Generator yielded {xs.length} values and finished"
  | .ok _ => throw (IO.userError "Iterator completed abruptly")
  | .error e => throw (IO.userError s!"Iterator search failed — {e}")

def twoAwaits : Program ObjectId := do
  let cap ← newIntrinsicCapability realm
  asyncFunctionStart cap (do
    let x ← Runtime.await realm (.number (Number.ofInt 42))
    let y ← Runtime.await realm x
    return .returnValue y)
  Program.issue (.replaceContexts [])
  return cap.promise

def reactions (init : Init) : IO Unit := do
  let frames : Runner.Frames (Runner.dispatch realm host) := Runner.frames realm host
  match Runner.follow init 20000 (fun _ => twoAwaits) frames with
  | .error e => throw (IO.userError s!"Async search failed — {e}")
  | .ok ⟨_,.error _,_,_⟩ => throw (IO.userError "Async start completed abruptly")
  | .ok ⟨h,.ok promise,s,_⟩ =>
    let some (.pending ..) := ((h.objects promise).bind Cell.promise).map PromiseSlots.state
      | throw (IO.userError "Expected pending Promise")
    match Runner.drain (Runner.dispatch realm host) frames (fun _ => realm) realm 20000 8 s h with
    | .error e => throw (IO.userError s!"Promise job search failed — {e}")
    | .ok batch =>
      let some (.fulfilled value) :=
        ((batch.heap.objects promise).bind Cell.promise).map PromiseSlots.state
        | throw (IO.userError "Expected fulfilled Promise")
      unless value = Value.number (Number.ofInt 42) ∧ batch.jobs.length = 2 do
        throw (IO.userError "Incorrect await value or job count")
      IO.println "Two awaits resumed through two Promise jobs, fulfilling with 42"

def evalSource (init : Init) (src : Grammar.Source) : IO String := do
  let test : Program (ParseResult Value) := do
    match ← Runner.script realm (.points src) with
    | .error err => return .error err
    | .ok (.normal (some value)) =>
      let json ← get realm.globalObject (key "JSON")
      let stringify ← getV realm json (key "stringify")
      return .ok (← call stringify json [value])
    | .ok (.normal none) => return .ok .undefined
    | .ok (.throw v) => .fail (.thrown v)
    | .ok _ => required none
  let search := Runner.follow (Runner.withReader init (Runner.chartReader 200000)) 20000
    (fun _ => test) (Runner.frames realm host)
  match Runner.Waiters.checkRuns (δ := Runner.dispatch realm host) rfl search with
  | .error why => throw (IO.userError s!"Script search failed — {why}")
  | .ok ⟨_,.ok (.error _),_,_⟩ => return "SyntaxError"
  | .ok ⟨_,.ok (.ok (.string output)),_,_⟩ =>
    unless UTF16.wellFormed output do throw (IO.userError "Unpaired surrogate in script output")
    return String.ofList ((UTF16.stringToCodePoints output).map (fun c => Char.ofNat c.val))
  | .ok ⟨_,.ok (.ok .undefined),_,_⟩ => return "undefined"
  | .ok ⟨_,.error (.thrown (.object o)),_,_⟩ =>
    throw (IO.userError s!"JavaScript threw object {o.id}")
  | .ok ⟨_,.error (.thrown _),_,_⟩ => throw (IO.userError "JavaScript threw a primitive")
  | .ok _ => throw (IO.userError "Unexpected script completion")

/-- Exercise ordinary Script semantics on the subset of expressions
obtained by enclosing JSON text in parentheses. No JSON-specific
evaluation rules are used. -/
def expression (init : Init) (input : String) : IO String := do
  let some s := Grammar.fromUnits (literalUnits input) | throw (IO.userError "Input too long")
  let some tree := Grammar.JSONReader.read realm.options.roundUp s
    | throw (IO.userError "The expression frontend accepts JSON source only")
  let src := JSON.Script.wrapped s
  let e : Runner.Entry := ⟨{},.Script,[],src,.parsed tree.refined tree.derived⟩
  evalSource (Runner.withParses init [e]) src

def script (init : Init) (input : String) : IO String := do
  let some s := Grammar.fromUnits (literalUnits input) | throw (IO.userError "Input too long")
  let src := UTF16.stringToCodePoints s
  evalSource init src

def moduleSource (name input : String) : IO Runner.Modules.UnitSource := do
  let some label := Grammar.fromUnits (literalUnits name) | throw (IO.userError "Module name too long")
  let some body := Grammar.fromUnits (literalUnits input) | throw (IO.userError "Module input too long")
  return ⟨label,body,false⟩

def moduleInputs : List String → IO (List Runner.Modules.UnitSource)
  | [] => pure []
  | "--json" :: name :: input :: rest => do
    let unit ← moduleSource name input
    return {unit with json := true} :: (← moduleInputs rest)
  | [_] => throw (IO.userError "Each module dependency requires a name and source")
  | name :: input :: rest => return (← moduleSource name input) :: (← moduleInputs rest)

def runModule (args : List String) : IO String := do
  let input :: deps := args | throw (IO.userError "Missing module entry source")
  let entry ← moduleSource "main" input
  let modules := entry :: (← moduleInputs deps)
  unless (modules.map (·.name)).Nodup do throw (IO.userError "Duplicate module name")
  let inspect : ObjectId → Program Value := fun ns => do
    let json ← get realm.globalObject (key "JSON")
    let stringify ← getV realm json (key "stringify")
    call stringify json [.object ns]
  match Runner.Modules.runTimed policies entry.name modules inspect 200000 20000 1000 1000 with
  | .error e => throw (IO.userError s!"Module search failed — {e}")
  | .ok ⟨_,.ok (.string output),_,_⟩ =>
    unless UTF16.wellFormed output do throw (IO.userError "Unpaired surrogate in module output")
    return String.ofList ((UTF16.stringToCodePoints output).map (fun c => Char.ofNat c.val))
  | .ok ⟨_,.error (.fault .syntaxError),_,_⟩ => return "SyntaxError"
  | .ok ⟨_,.error _,_,_⟩ => throw (IO.userError "Module loading, evaluation or observation completed abruptly")
  | .ok _ => throw (IO.userError "Expected a JSON representation of the module exports")

end TestHost

def roundTrip (init : TestHost.Init)
    (text : String) : IO String := do
  let some input := Grammar.fromUnits (literalUnits text) | throw (IO.userError "Input too long")
  let result := Runner.follow init 20000 fun _ =>
    Runner.roundTripJSON (RealmLayout.realm TestHost.policies) input
  match result with
  | .error reason => throw (IO.userError s!"Execution search failed — {reason}")
  | .ok ⟨_,.ok (.string output),_,_⟩ =>
    unless UTF16.wellFormed output do throw (IO.userError "Unpaired surrogate in JSON output")
    return String.ofList ((UTF16.stringToCodePoints output).map (fun c => Char.ofNat c.val))
  | .ok ⟨_,.ok _,_,_⟩ => throw (IO.userError "Expected a string")
  | .ok ⟨_,.error (.thrown (.object o)),_,_⟩ => throw (IO.userError s!"JavaScript threw object {o.id}")
  | .ok ⟨_,.error _,_,_⟩ => throw (IO.userError "Abrupt completion")

def compareLiterals (init : TestHost.Init) : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  repeat
    let row ← stream.getLine
    if row.isEmpty then break
    let [input,expected,ordinary] := row.trimAsciiEnd.toString.splitOn "\t"
      | throw (IO.userError "Malformed comparison row")
    let json ← roundTrip init input
    unless json == expected do throw (IO.userError s!"JSON {input} gave {json}, expected {expected}")
    let expr ← TestHost.expression init input
    unless expr == ordinary do throw (IO.userError s!"Script {input} gave {expr}, expected {ordinary}")
    count := count + 1
  if count = 0 then throw (IO.userError "No comparison rows")
  IO.println s!"{count} JSON texts and {count} ordinary Scripts agreed with the engine"

def compareScripts (init : TestHost.Init) : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  let mut bad := 0
  repeat
    let row ← stream.getLine
    if row.isEmpty then break
    let [input,expected] := row.trimAsciiEnd.toString.splitOn "\t"
      | throw (IO.userError "Malformed comparison row")
    let result ← try TestHost.script init (input.replace "␊" "\n")
                 catch e => pure s!"Error — {e}"
    if result != expected then
      IO.println s!"{input} gave {result}, expected {expected}"
      (← IO.getStdout).flush
      bad := bad + 1
    count := count + 1
  if count = 0 then throw (IO.userError "No script comparison rows")
  if bad > 0 then throw (IO.userError s!"{bad} of {count} Script comparisons failed")
  IO.println s!"{count} JavaScript sources agreed with the engine"

def compareModules : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  let mut bad := 0
  repeat
    let row ← stream.getLine
    if row.isEmpty then break
    let expected :: graph := (row.dropEnd 1).toString.splitOn "\t"
      | throw (IO.userError "Malformed module comparison row")
    let result ← try TestHost.runModule graph catch e => pure s!"Error — {e}"
    if result != expected then
      IO.println s!"{graph} gave {result}, expected {expected}"
      (← IO.getStdout).flush
      bad := bad + 1
    count := count + 1
  if count = 0 then throw (IO.userError "No module comparison rows")
  if bad > 0 then throw (IO.userError s!"{bad} of {count} module comparisons failed")
  IO.println s!"{count} module graphs agreed with the engine"

def TestHost.browserPolicies : RealmLayout.Policies :=
  {policies with browser := true, web := ⟨true,fun _ => false⟩}

def TestHost.browserProfile : Conformance.Profile :=
  {realm := RealmLayout.realm browserPolicies,htmlDDA := by decide}

def TestHost.profile : Conformance.Profile := {realm := TestHost.realm, htmlDDA := by decide}

def inspectSource (input : String) : IO Unit := do
  let src : Grammar.Source := input.toList.map (fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)
  let p := TestHost.profile
  let report {α : Type 1} {ε : Type} {entry : Grammar.SourceCode.Entry}
      {compile : Grammar.Node → Except ε α} (label : String)
      (result : SourceDecision.Result entry p.features src compile) : IO Unit := do
    match result with
    | .verified .. => IO.println s!"{label} accepted and all accepted trees translate"
    | .rejectedSource .. => IO.println s!"{label} rejected with no accepted parse"
    | .unresolved .. => throw (IO.userError s!"{label} has neither acceptance nor a syntax error")
    | .conflict .. => throw (IO.userError s!"{label} parses disagree on early errors")
    | .gap .. => throw (IO.userError s!"{label} has an accepted parse that fails translation")
  report "Script" (SourceAgreement.Internal.once SourceAgreement.fixed .script p.features src (SourceDecision.scripts p))
  report "Module" (SourceAgreement.Internal.once SourceAgreement.fixed .module p.features src (SourceDecision.modules p))

/-- Pinned draft examples for methods missing from the comparison engine.
Expected results follow IteratorZip, IteratorCloseAll and the individual
method algorithms, including strict probing without Get(result,"value"). -/
def TestHost.iteratorExamples (init : TestHost.Init) : IO Unit := do
  let cases := [
    ("let i=[1,2,3,4,5].values();Iterator.zip([i,i],{mode:\"longest\",padding:[9,8]}).toArray();","[[1,2],[3,4],[5,8]]"),
    ("Iterator.zip([[],[3,4],[]],{mode:\"longest\",padding:[7,8,9]}).toArray();","[[7,3,9],[7,4,9]]"),
    ("let k=Symbol();let t=Iterator.zipKeyed({a:[],[k]:[\"s\"],b:undefined},{mode:\"longest\",padding:{a:5}});let v=t.next().value;[Object.getPrototypeOf(v)===null,v.a,v[k],\"b\" in v,t.next().done];","[true,5,\"s\",false,true]"),
    ("let log=[];function* g(x){try{yield x;}finally{log.push(x);}}let it=Iterator.zip([g(1),g(2),g(3)]);let row=it.next().value;it.return();[row,log];","[[1,2,3],[3,2,1]]"),
    ("let log=[];let it={next(){return {get value(){log.push(1);}};},return(){log.push(2);return {};}};try{Iterator.zip([[],it],{mode:\"strict\"}).next();}catch(e){[e.name,log];}","[\"TypeError\",[2]]"),
    ("[Iterator.zip([]).next().done,Iterator.zipKeyed({}).next().done,Iterator.zip([[1],[2]],{mode:\"strict\"}).toArray()];","[true,true,[[1,2]]]"),
    ("let a=[1,2,3];[a.values().chunks(2).toArray(),a.values().windows(2).toArray(),a.values().windows(5,\"allow-partial\").toArray()];","[[[1,2],[3]],[[1,2],[2,3]],[[1,2,3]]]"),
    ("let a=[NaN,1,NaN];[a.values().includes(NaN,1),a.values().includes(1,Infinity),[1,null,undefined,2].values().join(\"x\")];","[true,false,\"1xxx2\"]"),
    ("let log=[];let i={get next(){log.push(0);},return(){log.push(1);throw 2;}};try{Iterator.prototype.includes.call(i,2,-1);}catch(e){[log,e.name];}","[[1],\"RangeError\"]")]
  for (source,expected) in cases do
    let actual ← TestHost.script init source
    unless actual == expected do
      throw (IO.userError s!"{source} gave {actual}, expected {expected}")
  IO.println s!"{cases.length} draft iterator examples passed"

def sourceFile (mode path : String) : IO Grammar.Source := do
  let input ← IO.FS.readFile path
  let input := if mode == "strict" then "\"use strict\";\n" ++ input else input
  let src : Grammar.Source := input.toList.map (fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)
  return src

/-- Parse complete files as source text without installing a harness or
evaluating user code. Strict Script mode prepends the directive required
by Test262. Keep non-decisions separate from syntax rejections. -/
def inspectFile (p : Conformance.Profile) (mode path : String) : IO Unit := do
  let src ← sourceFile mode path
  let status {α : Type 1} {ε : Type} {entry : Grammar.SourceCode.Entry}
      {compile : Grammar.Node → Except ε α}
      (result : SourceDecision.Result entry p.features src compile) : String :=
    match result with
    | .verified .. => "accepted"
    | .rejectedSource .. => "rejected"
    | .unresolved .. => "unresolved"
    | .conflict .. => "conflict"
    | .gap .. => "gap"
  let outcome ← match mode with
    | "script" | "strict" => pure (status (SourceAgreement.Internal.once SourceAgreement.fixed
        .script p.features src (SourceDecision.scripts p)))
    | "module" => pure (status (SourceAgreement.Internal.once SourceAgreement.fixed
        .module p.features src (SourceDecision.modules p)))
    | _ => throw (IO.userError s!"Unrecognized syntax mode {mode}")
  IO.println s!"{mode}\t{path}\t{outcome}"
  (← IO.getStdout).flush

def serveFiles (execute : String → String → IO String) : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let row ← stream.getLine
    if row.isEmpty then break
    let [mode,path] := (row.dropEndWhile fun c => c == '\n' || c == '\r').toString.splitOn "\t"
      | throw (IO.userError "Expected mode, tab and path")
    let status ← if mode == "ready" && path == "-" then pure "ready" else execute mode path
    IO.println s!"{mode}\t{path}\t{status}"
    (← IO.getStdout).flush

/-- Test262 `raw` files run with no harness at all, so the library list is empty. -/
def harnessPresent (raw : Bool) (paths : List String) : IO Unit := do
  if raw then
    unless paths.isEmpty do throw (IO.userError "Raw tests take no harness files")
  else
    unless paths.length ≥ 2 do throw (IO.userError "Expected assert.js and sta.js")

def runFiles (fuel : Nat) (policies : RealmLayout.Policies) (paths : List String) (raw := false) : IO Unit := do
  harnessPresent raw paths
  let libs ← paths.mapM fun path => SourceText.points <$> sourceFile "script" path
  let init := Runner.Series.prepare policies libs 200000 20000
  match init with
  | .error why => throw (IO.userError s!"Harness search failed — {why}")
  | .ok ⟨_,.ok true,_,_⟩ => pure ()
  | _ => throw (IO.userError "Harness did not complete normally")
  serveFiles fun mode path => do
    let (mode,expected) ← match mode.splitOn "/" with
      | [m] => pure (m,none)
      | [m,name] => pure (m,some name)
      | _ => throw (IO.userError "Malformed test mode")
    unless mode == "script" || mode == "strict" do throw (IO.userError "Expected Script mode")
    let text ← sourceFile mode path
    if let some name := expected then
      let some expected := Grammar.fromUnits (literalUnits name) | throw (IO.userError "Name too long")
      match Runner.Series.Negative.classify
          (Runner.Series.Negative.run policies libs init (.points text) expected fuel) with
      | .failed why =>
        IO.eprintln s!"{path} — {why}"
        pure "search-error"
      | .matched => pure "matched"
      | .mismatch => pure "mismatch"
      | .pending => pure "pending"
      | .abrupt => pure "unexpected"
    else
      match Runner.Series.classify (Runner.Series.run policies libs init (.points text) fuel) with
      | .failed why =>
        IO.eprintln s!"{path} — {why}"
        pure "search-error"
      | .syntaxError => pure "syntax-error"
      | .normal => pure "normal"
      | .pending => pure "pending"
      | .threw => pure "throw"
      | .unexpected => pure "unexpected"

def runRealmFiles (fuel : Nat) (policies : RealmLayout.Policies) (paths : List String) : IO Unit := do
  unless paths.length ≥ 2 do throw (IO.userError "Expected assert.js and sta.js")
  let libs ← paths.mapM fun path => SourceText.points <$> sourceFile "script" path
  let init := Runner.Series.Realms.prepare policies libs 200000 20000
  match init with
  | .error why => throw (IO.userError s!"Harness search failed — {why}")
  | .ok ⟨_,.ok true,_,_⟩ => pure ()
  | _ => throw (IO.userError "Harness did not complete normally")
  serveFiles fun mode path => do
    unless mode == "script" || mode == "strict" do throw (IO.userError "Expected Script mode")
    let text ← sourceFile mode path
    match Runner.Series.classify (Runner.Series.Realms.run policies libs init (.points text) fuel) with
    | .failed why =>
      IO.eprintln s!"{path} — {why}"
      pure "search-error"
    | .syntaxError => pure "syntax-error"
    | .normal => pure "normal"
    | .pending => pure "pending"
    | .threw => pure "throw"
    | .unexpected => pure "unexpected"
/-- A module fixture may re-export from a sibling test, including a
different test from the entry. Use the same-directory snapshot, never a
filesystem lookup based on an untrusted import specifier. -/
def fixtureDirectory (parent : System.FilePath) (modules : Bool) : IO Runner.Deferred.Directory := do
  let mut files := []
  let mut json := []
  let mut names := []
  for ent in ← parent.readDir do
    let some specifier := Grammar.fromUnits (literalUnits ("./" ++ ent.fileName))
      | throw (IO.userError "Fixture name too long")
    names := specifier :: names
    let script := if modules then ent.fileName.endsWith ".js" else ent.fileName.endsWith "_FIXTURE.js"
    if script && (← ent.path.symlinkMetadata).type == .file then
      let source ← sourceFile "module" ent.path.toString
      files := (specifier,SourceText.points source) :: files
    if ent.fileName.endsWith "_FIXTURE.json" && (← ent.path.symlinkMetadata).type == .file then
      let some source := Grammar.fromUnits (literalUnits (← IO.FS.readFile ent.path))
        | throw (IO.userError "JSON module source too long")
      json := (specifier,source) :: json
  return {sources := files,json,names := some names}

/-- Reuse immutable source text across tests. Module identities and the
heap are always per execution. The snapshot lasts for this batch. -/
def snapshotReader (modules : Bool) : IO (String → IO Runner.Deferred.Directory) := do
  let saved ← IO.mkRef ([] : List (System.FilePath × Runner.Deferred.Directory))
  return fun path => do
    let parent := (System.FilePath.mk path).parent.getD "."
    if let some files := (← saved.get).lookup parent then return files
    let files ← fixtureDirectory parent modules
    saved.modify fun dirs => (parent,files) :: dirs
    return files

def runAsyncFiles (fuel : Nat) (policies : RealmLayout.Policies) (paths : List String) (modules := false) : IO Unit := do
  unless paths.length ≥ 3 do throw (IO.userError "Expected assert.js, sta.js and doneprintHandle.js")
  let libs ← paths.mapM fun path => SourceText.points <$> sourceFile "script" path
  let setup := Runner.Series.Async.prepare policies libs 200000 20000
  match setup with
  | .error why => throw (IO.userError s!"Harness search failed — {why}")
  | .ok ⟨_,.ok (some _),_,_⟩ => pure ()
  | _ => throw (IO.userError "Harness did not complete normally")
  let snapshot ← snapshotReader modules
  serveFiles fun mode path => do
    unless (if modules then mode == "module" else mode == "script" || mode == "strict") do
      throw (IO.userError "Unexpected async test mode")
    let text ← sourceFile mode path
    let files ← snapshot path
    let (verdict,cause) ← if modules then do
      let some base := (System.FilePath.mk path).fileName | throw (IO.userError "Missing module name")
      let some name := Grammar.fromUnits (literalUnits ("./" ++ base)) | throw (IO.userError "Name too long")
      let answer := Runner.Series.AsyncModule.run policies libs setup name (.points text) files fuel 2000 100
      pure (Runner.Series.Async.classify answer,Runner.Series.Async.explain answer)
    else
      let answer := Runner.Series.Async.run policies libs setup (.points text) files fuel 2000 100
      pure (Runner.Series.Async.classify answer,Runner.Series.Async.explain answer)
    match verdict with
    | .completed => pure "completed"
    | .missing => pure "missing"
    | .duplicate => pure "duplicate"
    | .pending =>
      -- Async.completed_unhandled: the completion message was printed exactly
      -- once and only unhandled rejections remain.
      match cause with
      | .unhandled => pure "completed-unhandled-rejection"
      | _ => pure "pending"
    | .syntaxError => pure "syntax-error"
    | .threw => pure "throw"
    | .unexpected => pure "unexpected"
    | .failed why =>
      IO.eprintln s!"{path} — {why}"
      pure "search-error"

def runScheduledFiles (fuel : Nat) (policies : RealmLayout.Policies) (paths : List String) (raw := false) : IO Unit := do
  harnessPresent raw paths
  let libs ← paths.mapM fun path => SourceText.points <$> sourceFile "script" path
  let init := Runner.Series.ModuleEntry.prepare policies libs 200000 20000
  match init with
  | .error why => throw (IO.userError s!"Harness search failed — {why}")
  | .ok ⟨_,.ok true,_,_⟩ => pure ()
  | _ => throw (IO.userError "Harness did not complete normally")
  let snapshot ← snapshotReader false
  serveFiles fun mode path => do
    unless mode == "script" || mode == "strict" do throw (IO.userError "Expected Script mode")
    let text ← sourceFile mode path
    let files ← snapshot path
    let answer := Runner.Series.ScriptJobs.run policies libs init (.points text) files fuel 2000 100
    match Runner.Series.ScriptJobs.classify answer with
    | .failed why =>
      IO.eprintln s!"{path} — {why}"
      pure "search-error"
    | .syntaxError => pure "syntax-error"
    | .normal => pure "normal"
    | .pending =>
      match Runner.Series.ScriptJobs.explain answer with
      | .imports => pure "pending-import"
      | .tracker => pure "invalid-tracker"
      | .unhandled => pure "unhandled-rejection"
      | .other => pure "pending"
    | .threw => pure "throw"
    | .unexpected => pure "unexpected"

def runModuleFiles (fuel : Nat) (policies : RealmLayout.Policies) (paths : List String) (raw := false) : IO Unit := do
  harnessPresent raw paths
  let libs ← paths.mapM fun path => SourceText.points <$> sourceFile "script" path
  let init := Runner.Series.ModuleEntry.prepare policies libs 200000 20000
  match init with
  | .error why => throw (IO.userError s!"Harness search failed — {why}")
  | .ok ⟨_,.ok true,_,_⟩ => pure ()
  | _ => throw (IO.userError "Harness did not complete normally")
  let snapshot ← snapshotReader true
  serveFiles fun mode path => do
    let expected ← match mode.splitOn "/" with
      | ["module"] => pure none
      | ["module",stage,kind] => do
        let phase : Runner.Series.ModuleNegative.Phase ← match stage with
          | "resolution" => pure .resolution
          | "runtime" => pure .runtime
          | _ => throw (IO.userError "Invalid negative phase")
        let some typ := Grammar.fromUnits (literalUnits kind) | throw (IO.userError "Name too long")
        pure (some (phase,typ))
      | _ => throw (IO.userError "Expected Module mode")
    let some base := (System.FilePath.mk path).fileName | throw (IO.userError "Missing module name")
    let some name := Grammar.fromUnits (literalUnits ("./" ++ base)) | throw (IO.userError "Name too long")
    let text ← sourceFile "module" path
    let files ← snapshot path
    if let some (phase,typ) := expected then
      match Runner.Series.ModuleNegative.classify (Runner.Series.ModuleNegative.run
          policies libs init name (.points text) files phase typ fuel 2000 100) with
      | .matched => return "matched"
      | .mismatch => return "mismatch"
      | .pending => return "pending"
      | .abrupt => return "unexpected"
      | .failed why =>
        IO.eprintln s!"{path} — {why}"
        return "search-error"
    match Runner.Series.ModuleEntry.classify
        (Runner.Series.ModuleEntry.run policies libs init name (.points text) files fuel 2000 100) with
    | .ok .fulfilled => pure "normal"
    | .ok .pending => pure "pending"
    | .ok .syntaxError => pure "syntax-error"
    | .ok (.resolutionError _ _) => pure "resolution-error"
    | .ok (.rejected _ _) => pure "rejected"
    | .error why =>
      IO.eprintln s!"{path} — {why}"
      pure "search-error"

/-- Inspect a complete Promise-only schedule. No expression or extra
user callback is run to stringify the value after the last job. -/
def promiseScript (text : String) : IO Unit := do
  let some raw := Grammar.fromUnits (literalUnits text) | throw (IO.userError "Input too long")
  let src := SourceText.points (UTF16.stringToCodePoints raw)
  match Runner.RecordJobs.run TestHost.policies src 200000 20000 2000 with
  | .error why => throw (IO.userError s!"Schedule search failed — {why}")
  | .ok source =>
    let x := source.schedule
    let label := match Runner.RecordJobs.status x.outcome x.final with
      | .normal => "normal"
      | .threw => "throw"
      | .syntaxError => "syntax-error"
      | .unhandled => "unhandled-rejection"
      | .tracker => "invalid-tracker"
      | .imports => "pending-import"
      | .pending => "pending"
      | .abrupt => "abrupt"
    let count := x.events.length
    IO.println s!"{label}\t{count}\t{4*(count+1)}"

/-- Host options precede the mode. AgentCanSuspend() is host-defined, and
Test262 files flagged CanBlockIsFalse require a host where it is false. -/
def hostOptions (policies : RealmLayout.Policies) (raw : Bool) :
    List String → RealmLayout.Policies × Bool × List String
  | "--test262-annex-b" :: rest =>
    hostOptions {policies with browser := true, web := ⟨true,fun _ => false⟩} raw rest
  | "--test262-cannot-suspend" :: rest => hostOptions {policies with agentCanSuspend := false} raw rest
  | "--test262-html-dda" :: rest =>
    let web : Value.WebCompat := ⟨true,fun o => decide (o = Runner.Series.Realms.htmlDDA)⟩
    hostOptions {policies with browser := true, web := web} raw rest
  | "--test262-raw" :: rest => hostOptions policies true rest
  | rest => (policies,raw,rest)

def main (args : List String) : IO Unit := do
  let (policies,raw,tests) := hostOptions TestHost.policies false args
  let optioned := tests.length < args.length
  let (fuel,tests) ← match tests with
    | "--test262-fuel" :: n :: mode :: rest => do
      let some limit := n.toNat? | throw (IO.userError "Expected a positive execution limit")
      unless limit > 0 && ["--test262-scheduled", "--test262-modules", "--test262-async-modules",
          "--test262-async", "--test262-realms", "--test262-files"].contains mode do
        throw (IO.userError "Expected a positive execution limit and Test262 execution mode")
      pure (limit,mode :: rest)
    | "--test262-fuel" :: _ => throw (IO.userError "Missing execution limit or Test262 mode")
    | _ => pure (20000,tests)
  if let "--test262-scheduled" :: paths := tests then return ← runScheduledFiles fuel policies paths raw
  if let "--test262-modules" :: paths := tests then return ← runModuleFiles fuel policies paths raw
  if let "--test262-async-modules" :: paths := tests then return ← runAsyncFiles fuel policies paths true
  if let "--test262-async" :: paths := tests then return ← runAsyncFiles fuel policies paths
  if let "--test262-realms" :: paths := tests then return ← runRealmFiles fuel policies paths
  if let "--test262-files" :: paths := tests then return ← runFiles fuel policies paths raw
  if raw then throw (IO.userError "Raw tests need --test262-scheduled, --test262-files or --test262-modules")
  if tests == ["--syntax-files"] then
    let profile := if policies.browser then TestHost.browserProfile else TestHost.profile
    let stream ← IO.getStdin
    repeat
      let row ← stream.getLine
      if row.isEmpty then break
      let [mode,path] := (row.dropEndWhile fun c => c == '\n' || c == '\r').toString.splitOn "\t"
        | throw (IO.userError "Expected mode, tab and path")
      inspectFile profile mode path
    return
  if optioned then
    throw (IO.userError "Expected a Test262 mode")
  if args.head? == some "--promise-script" then
    for input in args.drop 1 do promiseScript input
    return
  if args.head? == some "--check-source" then
    for input in args.drop 1 do inspectSource input
    return
  if args == ["--module-examples"] then
    match ModuleExamples.checkAll TestHost.realm 200000 20000 100 with
    | .ok _ => IO.println "All nine draft module examples have checked execution traces"
    | .error reason => throw (IO.userError reason)
    return
  if args == ["--compare-modules"] then return ← compareModules
  if args.head? == some "--module" then
    IO.println (← TestHost.runModule (args.drop 1))
    return
  let init := Runner.startRealm TestHost.realm TestHost.host 20000
  match Runner.report init with
  | .error reason => throw (IO.userError reason)
  | .ok next =>
    if args.isEmpty then
      IO.println s!"Initialized realm, next free object {next}"
      let input := "{\"a\":[null,true,false,17],\"z\":\"\\ud800\",\"a\":[0,2,3],\"__proto__\":42}"
      let output ← roundTrip init input
      unless output == "{\"a\":[0,2,3],\"z\":\"\\ud800\",\"__proto__\":42}" do
        throw (IO.userError s!"Unexpected JSON round trip {output}")
      IO.println output
      let edge ← roundTrip init "[-0,-1.25,0.1,5e-324,1.7976931348623157e308,1e400,1e-400]"
      unless edge == "[0,-1.25,0.1,5e-324,1.7976931348623157e+308,null,0]" do
        throw (IO.userError s!"Unexpected number round trip {edge}")
      IO.println edge
      TestHost.iterators init
      TestHost.reactions init
      let expr ← TestHost.expression init "{\"__proto__\":null,\"key\":[1.5,-42,true]}"
      unless expr == "{\"key\":[1.5,-42,true]}" do
        throw (IO.userError s!"Unexpected Script evaluation {expr}")
      IO.println s!"Ordinary script produced {expr}"
      let early ← TestHost.expression init "{\"__proto__\":null,\"__proto__\":{}}"
      unless early == "SyntaxError" do throw (IO.userError "Expected duplicate prototype early error")
      IO.println "Script rejected a duplicate prototype setter"
      for (source,expected) in [
          ("const xs = [0,1,2];xs.map(x=>x+1);","[1,2,3]"),
          ("let x = 5; eval(\"x+1;\");","6"),
          ("debugger\n/([a-z]+)([0-9]+)/.exec(\"a42\");","[\"a42\",\"a\",\"42\"]"),
          -- The synchronous timeout in this revision leaves [[Result]] unchanged.
          ("let a=new Int32Array(new SharedArrayBuffer(4));Atomics.wait(a,0,0,0);","\"ok\""),
          ("let a=new Int32Array(new SharedArrayBuffer(4));[Atomics.wait(a,0,0,2.5),Date.now()];","[\"ok\",3]"),
          ("function*x(){async(yield)=>{};}","SyntaxError"),
          ("const f=async(x=await(0))=>x;typeof f(3);","\"object\""),
          ("let = ;","SyntaxError")] do
        let actual ← TestHost.script init source
        unless actual == expected do throw (IO.userError s!"Unexpected script result {actual}")
      IO.println "Source, closures, eval, regexp captures and syntax rejection passed"
      for text in ["async(x=await(0))=>x;","async(x=await+this)=>{};"] do
        let src : Grammar.Source := text.toList.map (fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)
        match ArrowAudit.Initializers.probe TestHost.policies (.points src) [] with
        | .error reason => throw (IO.userError s!"Missing async parameter suspension: {reason}")
        | .ok _ => pure ()
      IO.println "Two calls suspended during async arrow parameter initialization"
      for (text,kind) in [
          ("let C; async function f(){ C=class{ x=await 0; }; } f(); C;",
            ClassEarlyAudit.Initializers.Kind.wait),
          ("function* f(){ return class{ x=yield 0; }; } f().next().value;",.yield),
          ("function* f(){ return class{ #x=yield; }; } f().next().value;",.yield)] do
        let src : Grammar.Source := text.toList.map (fun c => ⟨c.val.toNat, by have := c.valid; omega⟩)
        match ClassEarlyAudit.Initializers.probe TestHost.policies (.points src) kind with
        | .error reason => throw (IO.userError s!"Missing field initializer witness: {reason}")
        | .ok _ => pure ()
      IO.println "Three field initializer calls reached await or yield without a normal return"
      let observed ← TestHost.runModule [
        "import {x} from \"a\"; export const y=await (x+2);", "a", "export const x=40;"]
      unless observed == "{\"y\":42}" do throw (IO.userError s!"Unexpected module exports {observed}")
      IO.println s!"Module graph with top-level await produced {observed}"
      for (source,expected) in [
          ("let a=new Int32Array(new SharedArrayBuffer(4));let w=Atomics.waitAsync(a,0,0,5e-324);export let result=await w.value;export let elapsed=Date.now();", "{\"elapsed\":1,\"result\":\"timed-out\"}"),
          ("let a=new Int32Array(new SharedArrayBuffer(4));let w=Atomics.waitAsync(a,0,0,2.5);export let result=await w.value;export let elapsed=Date.now();export let remaining=Atomics.notify(a,0);", "{\"elapsed\":3,\"remaining\":0,\"result\":\"timed-out\"}"),
          ("let a=new Int32Array(new SharedArrayBuffer(4));let w=Atomics.waitAsync(a,0,0,2);export let first=await w.value;export let second=await Atomics.waitAsync(a,0,0,3).value;export let elapsed=Date.now();", "{\"elapsed\":5,\"first\":\"timed-out\",\"second\":\"timed-out\"}")] do
        let timed ← TestHost.runModule [source]
        unless timed == expected do throw (IO.userError s!"Unexpected timeout result {timed}")
      IO.println "Subnormal, fractional and consecutive waitAsync timer jobs passed"
    else if args == ["--iterator-examples"] then TestHost.iteratorExamples init
    else if args == ["--compare-scripts"] then compareScripts init
    else if args == ["--compare"] then compareLiterals init
    else if args.head? == some "--script" then
      for arg in args.drop 1 do IO.println (← TestHost.script init arg)
    else if args.head? == some "--expression" then
      for arg in args.drop 1 do IO.println (← TestHost.expression init arg)
    else
      for arg in args do IO.println (← roundTrip init arg)
