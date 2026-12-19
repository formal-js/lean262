import Ecma262.Runtime.Script

namespace Checks.LiteralObjects
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.LiteralObjects

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096

variable (r : Realm) {δ : Dispatch} {h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ : Heap}
  {obj src iter opening fn result doneResult : ObjectId}

theorem trailing_comma (xs : List IR.Element) :
    arrayParts [.word [91],.literal (.elements xs),.word [44],.word [93]] = .ok xs := rfl

theorem trailing_elision (xs : List IR.Element) (width : Nat) :
    arrayParts [.word [91],.literal (.elements xs),.word [44],.literal (.elision width),
      .word [93]] = .ok (xs ++ [.elision width]) := rfl

theorem elision_sets_length_once (start n : Nat)
    (update : Executes δ h (.invoke obj (.set lengthKey
      (.number (Number.ofInt (start+n))) (.object obj))) h₁ (.ok true)) :
    Runs δ h (arrayAccumulation r obj start [.elision n]) h₁ (.ok (start+n)) :=
  .step update .done

theorem length_failure_stops_before_element (expr : Evaluation)
    (update : Executes δ h (.invoke obj (.set lengthKey
      (.number (Number.ofInt (2^32))) (.object obj))) h₁ (.error (.fault .rangeError))) :
    Runs δ h (arrayAccumulation r obj (2^32-1) [.elision 1,.single expr]) h₁
      (.error (.fault .rangeError)) :=
  .step update .done

def callable : Cell := {base := Ordinary.create none, callable := true}

/-- The first spread value has already been defined when the second
iteration fails. There is no call to return on a failed step. -/
theorem spread_one_then_error (v : Value) (failure : Abrupt)
    (method : Executes δ h (.invoke src (.get (.sym r.iteratorSymbol) (.object src)))
      h₁ (.ok (.object opening)))
    (canOpen : h₁.objects opening = some callable)
    (openIt : Executes δ h₁ (.invoke opening (.call (.object src) [])) h₂ (.ok (.object iter)))
    (next : Executes δ h₂ (.invoke iter (.get (key "next") (.object iter)))
      h₃ (.ok (.object fn)))
    (canCall : h₃.objects fn = some callable)
    (first : Executes δ h₃ (.invoke fn (.call (.object iter) [])) h₄ (.ok (.object result)))
    (notDone : Executes δ h₄ (.invoke result (.get (key "done") (.object result)))
      h₅ (.ok (.boolean false)))
    (value : Executes δ h₅ (.invoke result (.get (key "value") (.object result))) h₆ (.ok v))
    (define : Executes δ h₆ (.invoke obj (.defineOwn (key "0") (dataDescriptor v))) h₇ (.ok true))
    (stillCallable : h₇.objects fn = some callable)
    (second : Executes δ h₇ (.invoke fn (.call (.object iter) [])) h₈ (.error failure)) :
    Runs δ h (accumulateSpread r obj 0 (.done (.value (.object src)))) h₈ (.error failure) := by
  refine .step method (.step (.read canOpen) (.step (.read canOpen) (.step openIt (.step next ?_))))
  refine .loop (.more (h' := h₇) (next := 1) ?_ (.abrupt ?_)) .done
  · refine .step (.read canCall) (.step first (.step notDone (.step value ?_)))
    have zero : Number.ToString (Number.ofInt 0) decimal (lit "0") := by rfl
    exact .step (.format zero) (.step define .done)
  · exact .step (.read stillCallable) (.step second .done)

def pair : LiteralDefinition :=
  .pair (textName (lit "__proto__")) (.done (.value .null)) none

/-- The lowered `__proto__: null`, which denotes `pair`. -/
def pairCode : IR.Property := .pair (.text (lit "__proto__")) (.literal .null)

theorem pairCode_denote : pairCode.denote r = pair := rfl

theorem duplicate_proto_rejected :
    objectParts [.word [123],.literal (.definitions [pairCode,pairCode]),.word [125]] =
      .error .syntaxError := rfl

theorem json_duplicate_allowed :
    objectParts [.word [123],.literal (.definitions [pairCode,pairCode]),.word [125]] true =
      .ok (Runtime.Syntax.result (.object [pairCode,pairCode] true)) := rfl

theorem only_colon_static_proto (expr : IR.Code) (tree : OrdinaryFunctionSyntax) (kind : MethodKind) :
    duplicateProto [pairCode,.shorthand (lit "__proto__") expr,
      .method tree (.text (lit "__proto__")) kind,.generatorMethod tree (.text (lit "__proto__")),
      .pair (.computed expr) expr,.spread expr] false = false := rfl

theorem cover_not_initializer (parts : List Runtime.Syntax.Part) :
    production {} .CoverInitializedName parts = .error .syntaxError := rfl

theorem string_token_proto (expr : Runtime.Syntax.Expr) :
    (match literalPropertyName [Runtime.Syntax.result (.literal (.string (lit "__proto__")))] with
      | .ok name => staticProtoSetter (.pair name expr.code)
      | .error _ => false) = true := rfl

theorem proto_skips_name_inference
    (named : (Key ⊕ PrivateName) → Program Value)
    (change : Executes δ h (.invoke obj (.setProto none)) h₁ (.ok true)) :
    Runs δ h (definePair r obj (textName (lit "__proto__")) (.done (.value .null))
      (some named) false) h₁ (.ok ()) :=
  .step change .done

theorem primitive_proto_ignored (obj : ObjectId) :
    definePair r obj (textName (lit "__proto__")) (.done (.value (.boolean true)))
      none false = .done () := rfl

theorem json_proto_is_data
    (define : Executes δ h (.invoke obj (.defineOwn (key "__proto__") (dataDescriptor .null)))
      h₁ (.ok true)) :
    Runs δ h (propertyDefinitionEvaluation r obj [pair] true) h₁ (.ok ()) :=
  .step define .done

theorem computed_proto_is_data
    (define : Executes δ h (.invoke obj (.defineOwn (key "__proto__") (dataDescriptor .null)))
      h₁ (.ok true)) :
    Runs δ h (definePair r obj (computedName r (.done (.value (.string (lit "__proto__")))))
      (.done (.value .null)) none false) h₁ (.ok ()) :=
  .step define .done

theorem named_symbol (s : SymbolId) (fnValue : Value)
    (named : (Key ⊕ PrivateName) → Program Value)
    (create : Runs δ h (named (.inl (.sym s))) h₁ (.ok fnValue))
    (define : Executes δ h₁ (.invoke obj (.defineOwn (.sym s) (dataDescriptor fnValue)))
      h₂ (.ok true)) :
    Runs δ h (definePair r obj (computedName r (.done (.value (.symbol s))))
      (.raise .typeError) (some named) false) h₂ (.ok ()) := by
  apply Runs.bind_normal create
  exact .step define .done

theorem throwing_key_precedes_initializer (obj : ObjectId) (init : Evaluation)
    (named : (Key ⊕ PrivateName) → Program Value) (failure : Abrupt) :
    definePair r obj (computedName r (.fail failure)) init (some named) false =
      .fail failure := rfl

theorem object_spread (k : Key) (v : Value)
    (keys : Executes δ h (.invoke src .ownKeys) h₁ (.ok [k]))
    (desc : Executes δ h₁ (.invoke src (.own k)) h₂
      (.ok (some ⟨.data .undefined false,true,false⟩)))
    (read : Executes δ h₂ (.invoke src (.get k (.object src))) h₃ (.ok v))
    (define : Executes δ h₃ (.invoke obj (.defineOwn k (dataDescriptor v))) h₄ (.ok true)) :
    Runs δ h (propertyDefinitionEvaluation r obj [.spread (.done (.value (.object src)))])
      h₄ (.ok ()) :=
  .step keys (.step desc (.step read (.step define .done)))


def lb : Token := ⟨[91],false,[]⟩
def rb : Token := ⟨[93],false,[]⟩
def lc : Token := ⟨[123],false,[]⟩
def rc : Token := ⟨[125],false,[]⟩
def sep : Token := ⟨[44],false,[]⟩
def idToken : Token := ⟨[121,105,101,108,100],false,[]⟩

def holes : Parse {} .ArrayLiteral [] [lb,sep,sep,rb] := by
  refine Derivation.call (part := [lb,sep,sep,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := lb) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := [sep,sep]) (ts := [rb])
    (r := ⟨[],[.call .Elision [], .word [44]],.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl (.word (t := rb) rfl .done)
  refine Derivation.call (g := productions {}) (nt := .Elision) (part := [sep]) (ts := [sep,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := sep) rfl .done) rfl (.word (t := sep) rfl .done)

def shorthand : Parse {} .ObjectLiteral [] [lc,idToken,sep,rc] := by
  refine Derivation.call (part := [lc,idToken,sep,rc]) (ts := [])
    (r := ⟨[],[.word [123], .call .PropertyDefinitionList [.pass .Yield,.pass .Await],
      .opt (.word [44]),.word [125]],.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := lc) rfl ?_) rfl .done
  refine Derivation.call (part := [idToken]) (ts := [sep,rc]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.take (.word (t := sep) rfl (.word (t := rc) rfl .done)))
  refine Derivation.call (g := productions {}) (nt := .PropertyDefinition) (part := [idToken]) (ts := [sep,rc]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (g := productions {}) (nt := .IdentifierReference) (part := [idToken]) (ts := [sep,rc])
    (r := ⟨[(.Yield,false)],[.word [121,105,101,108,100]],.always⟩)
    (.tail _ (.head _)) (by simp [bindArgs]) (.word (t := idToken) rfl .done) rfl .done

theorem shorthand_nodes :
    (propertyDefinitionNodes (root shorthand)).map Node.symbol = [some .PropertyDefinition] := by rfl

theorem shorthand_propname :
    propertyNameList r (root shorthand) = .done [lit "yield"] := by rfl

theorem holes_translate :
    ScriptSyntax.translateBody r {} {} (root holes) =
      .ok (ScriptSyntax.ofPart (Runtime.Syntax.result (.array [.elision 2]))) := by rfl

theorem shorthand_translate :
    ScriptSyntax.translateBody r {} {} (root shorthand) =
      .ok (ScriptSyntax.ofPart (Runtime.Syntax.result (.object [
        .shorthand (lit "yield") (.identifier (lit "yield") false)] false))) := by rfl

def arrayCell (n : Nat) : Cell := {base := arrayBase (some r.arrayProto) n,flavor := .array}

theorem holes_runtime (fresh : h.objects obj = none) :
    Runs (objectDispatch r) h (arrayLiteral r [.elision 2])
      ((h.set obj (arrayCell r 0)).set obj (arrayCell r 2)) (.ok (.object obj)) := by
  have present := h.get_set obj (arrayCell r 0)
  let n := Value.number (Number.ofInt 2)
  let desc : Descriptor := {fields := .data (some n) none}
  refine .step (.alloc fresh) (.step (response := .ok true) (h' := (h.set obj (arrayCell r 0)).set obj (arrayCell r 2)) (.invoke present
    (body := ordinarySet obj lengthKey n (.object obj)) rfl ?_) .done)
  have own : Executes (objectDispatch r) (h.set obj (arrayCell r 0))
      (.invoke obj (.own lengthKey)) (h.set obj (arrayCell r 0))
        (.ok (some ⟨.data (.number (Number.ofInt 0)) true,false,false⟩)) :=
    .invoke present (body := .done ((arrayCell r 0).base.own lengthKey)) rfl .done
  refine .step own (.step own (.step (response := .ok true) (h' := (h.set obj (arrayCell r 0)).set obj (arrayCell r 2)) (.invoke present
    (body := arrayDefine r obj (arrayCell r 0) lengthKey desc) rfl ?_) .done))
  have initial : arrayLength (arrayCell r 0) 0 true := ⟨by decide,rfl⟩
  have conversion : interpret (toUint32 r.options n) = .done (Number.ofInt 2) := by
    change Program.done (Number.ofInt (toFixedSizeInteger
      (.finite (Number.ofInt 2).intForBits) false 32 (by decide))) = _
    rw [show toFixedSizeInteger (.finite (Number.ofInt 2).intForBits) false 32
      (by decide) = 2 by decide]
  have same : (Number.ofInt 2).sameValueZero (Number.ofInt 2) = true := by decide
  have two : (Number.ofInt 2).toUint32 = 2 := by decide
  simp only [arrayDefine, ↓reduceIte, arraySetLength, desc, conversion,
    show interpret (toNumber r.options n) = .done (Number.ofInt 2) by rfl,
    bind, Program.bind, Program.done, same, two]
  refine .step (.readArray present initial) ?_
  have overwrite (proto : Option ObjectId) (p q : Property) :
      ((Ordinary.create proto).put lengthKey p).put lengthKey q =
        (Ordinary.create proto).put lengthKey q := by
    simp [Ordinary.put, Ordinary.create]
    funext j
    by_cases eq : j = lengthKey <;> simp [eq]
  have resized : (resize (arrayCell r 0).base 0 true desc 2 none).2 = (arrayCell r 2).base := by
    exact overwrite (some r.arrayProto)
      ⟨.data (.number (Number.ofInt 0)) true,false,false⟩
      ⟨.data (.number (Number.ofInt 2)) true,false,false⟩
  simp only [desc] at resized
  refine .step (.write present) ?_
  simp only [resized]
  exact .done

end Checks.LiteralObjects
