module

public import Ecma262.Runtime.DynamicAudit.Parse

@[expose] public section

namespace Ecma262.Runtime.DynamicAudit
open Grammar Grammar.SourceCode

def builtin : DynamicKind → Builtin
  | .normal => .functionCtor
  | .generator => .generatorFunctionCtor false
  | .asynchronous => .asyncFunctionCtor
  | .asyncGenerator => .generatorFunctionCtor true

def constructor (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (args : List Value) (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  match kind with
  | .normal => functionConstructor r ctor nt args opts
  | .generator => generatorFunctionConstructor r ctor nt false args opts
  | .asynchronous => asyncFunctionConstructor r ctor nt args opts
  | .asyncGenerator => generatorFunctionConstructor r ctor nt true args opts

def create (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (xs : List Value) (v : Value) (opts : ScriptSyntax.Options := {}) : Program ObjectId :=
  match kind with
  | .normal => createDynamicFunction r ctor nt xs v opts
  | .generator => createDynamicGenerator r ctor nt false xs v opts
  | .asynchronous => createDynamicFunctionOfKind r ctor nt true xs v opts
  | .asyncGenerator => createDynamicGenerator r ctor nt true xs v opts

theorem dispatched (kind : DynamicKind) (r : Realm) (ctor target : ObjectId)
    (args : List Value) (recv : Value) (opts : ScriptSyntax.Options := {}) :
    builtinCall r ctor (builtin kind) recv args opts =
      (do return .object (← constructor kind r ctor none args opts)) ∧
    builtinConstruct r ctor (builtin kind) args target opts =
      some (constructor kind r ctor (some target) args opts) := by
  cases kind <;> exact ⟨rfl,rfl⟩

theorem no_arguments (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (opts : ScriptSyntax.Options := {}) :
    constructor kind r ctor nt [] opts = create kind r ctor nt [] (.string JSString.empty) opts := by
  cases kind <;> rfl

theorem argument_split (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (nt : Option ObjectId)
    (xs : List Value) (body : Value) (opts : ScriptSyntax.Options := {}) :
    constructor kind r ctor nt (xs ++ [body]) opts = create kind r ctor nt xs body opts := by
  cases kind <;> simp [constructor,create,functionConstructor,asyncFunctionConstructor,
    generatorFunctionConstructor]

def grammar : DynamicKind → DynamicGrammar
  | .normal => dynamicGrammar false
  | .generator => dynamicGeneratorGrammar false
  | .asynchronous => dynamicGrammar true
  | .asyncGenerator => dynamicGeneratorGrammar true

def fallback : DynamicKind → Realm → ObjectId
  | .normal => Realm.functionProto
  | .generator => fun r => r.generatorFunctionProto false
  | .asynchronous => Realm.asyncFunctionProto
  | .asyncGenerator => fun r => r.generatorFunctionProto true

theorem grammar_agreement (kind : DynamicKind) (params body : JSString) :
    (grammar kind).parameterFlags = kind.parameterFlags ∧
    (grammar kind).bodyGoal = kind.bodyGoal ∧
    (grammar kind).bodyFlags = kind.bodyFlags ∧
    (grammar kind).expressionGoal = kind.expressionGoal ∧
    (grammar kind).fallback = fallback kind ∧
    (grammar kind).source params body = kind.assemble params body := by
  cases kind <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {r : Realm} {δ : Dispatch} {h h' : Heap}

theorem host_string {o : ObjectId} {s : JSString} (host : δ.host.codeForEval h o = some s) :
    Runs δ h (dynamicString r (.object o)) h (.ok s) := by
  refine .step .codeForEval ?_
  rw [host]
  exact .done

theorem host_fallback {o : ObjectId} {result : Outcome JSString}
    (host : δ.host.codeForEval h o = none)
    (coercion : Runs δ h (interpret (toJSString r.options (.object o))) h' result) :
    Runs δ h (dynamicString r (.object o)) h' result := by
  refine .step .codeForEval ?_
  rw [host]
  exact coercion

/-- Each parameter conversion can run arbitrary user code and affect the
host's response for the next one. Carry every intermediate heap. -/
inductive Converted (δ : Dispatch) (r : Realm) : Heap → List Value → Heap → List JSString → Prop
  | nil : Converted δ r initial [] initial []
  | cons (step : Runs δ initial (dynamicString r x) mid (.ok text))
      (tail : Converted δ r mid xs finish rest) :
      Converted δ r initial (x :: xs) finish (text :: rest)

theorem Converted.run {xs : List Value} {texts : List JSString}
    (steps : Converted δ r h xs h' texts) :
    Runs δ h (xs.mapM (dynamicString r)) h' (.ok texts) := by
  suffices loop : ∀ acc, Runs δ h (List.mapM.loop (dynamicString r) xs acc)
      h' (.ok (acc.reverse ++ texts)) from loop []
  induction steps with
  | nil => intro acc; rw [List.append_nil]; exact .done
  | cons step _ ih =>
    intro acc
    rw [List.mapM.loop]
    apply Runs.bind_normal step
    simpa using ih (_ :: acc)

theorem Converted.strings (xs : List JSString) :
    Converted δ r h (xs.map Value.string) h xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ tail => exact .cons .done tail

/-- Converted parameter and body strings, original argument identities,
and the exact UTF-16 function source are supplied to a single host hook. -/
def request (r : Realm) (xs : List Value) (v : Value) {kind : DynamicKind}
    {texts : List JSString} {body : JSString} (src : DynamicSource kind texts body) : Compilation :=
  ⟨r,texts,body,src.full,.function,xs,v⟩

theorem build (s : JSString) (units : Units) (source : s.val = units) :
    Runs δ h (buildString units) h (.ok s) := by
  subst units
  exact .step (.string s.property) .done

end Ecma262.Runtime.DynamicAudit
