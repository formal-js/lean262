import Ecma262.Runtime.DynamicAudit
import Ecma262.Runtime.ParseScript
import Checks.ParameterErrors
import Checks.ClassAudit
import Checks.CallAudit
import Checks.SourceSuccess

namespace Checks.DynamicAudit
open Ecma262 Ecma262.Grammar Ecma262.Grammar.SourceCode Ecma262.Runtime Ecma262.Runtime.DynamicAudit
open Checks.ClassAudit (breakT breakStmt)
open Checks.ClassSyntax (semi)
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- All four independent body goals admit the tokens at the grammar level. -/
def badBody (kind : DynamicKind) : Parse {} kind.bodyGoal kind.bodyFlags [breakT,semi] := by
  cases kind
  all_goals firstRule [breakT,semi]
  case' generator => firstRule [breakT,semi]
  case' asynchronous => firstRule [breakT,semi]
  case' asyncGenerator => firstRule [breakT,semi]
  all_goals
    firstRule [breakT,semi]
    refine .take ?_
    iterate 2 firstRule [breakT,semi]
    exact breakStmt (rest := []) .done

/-- Translation alone does not check a break with no enclosing target. -/
theorem translation_insufficient (kind : DynamicKind) (r : Realm) :
    checkTranslation (ScriptSyntax.translateBody {r with browser := false} {} {}
      (root (badBody kind))) = .done () := by
  cases kind <;> rfl

/-- The independent body check must fail before the expression parse. -/
theorem rejected_at_body (kind : DynamicKind) (r : Realm) (ctor : ObjectId)
    (source : JSString) (p : Node) :
    afterBody kind {r with browser := false} ctor source p (root (badBody kind)) =
      .raise .syntaxError := by
  apply body_error
  cases kind <;> rfl


open Checks.ParameterErrors (x comma left right patterns duplicate)

def duplicateParameters (kind : DynamicKind) :
    Parse {} .FormalParameters kind.parameterFlags [x,comma,x,comma,left,right] := by
  exact Derivation.call (part := [x,comma,x,comma,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (patterns .done) rfl .done

def simpleParameters (kind : DynamicKind) :
    Parse {} .FormalParameters kind.parameterFlags [x,comma,x] := by
  exact Derivation.call (part := [x,comma,x]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (duplicate .done) rfl .done

/-- This error is independent of the source for the body. The simple
list is still eligible at this stage, pending the later strictness check. -/
theorem parameter_stage (kind : DynamicKind) :
    checkParameterFragment {} (root (duplicateParameters kind)) = .error .syntaxError ∧
    checkParameterFragment {} (root (simpleParameters kind)) = .ok () := by
  cases kind <;> exact ⟨rfl,rfl⟩

def hi : JSString := ⟨[0xD800],by decide⟩
def lo : JSString := ⟨[0xDC00],by decide⟩

/-- Parameter separation and body wrapping must occur before decoding
UTF-16, preserving lone surrogates on both sides of the comma. -/
def isolated (kind : DynamicKind) : DynamicSource kind [hi,lo] hi where
  joined := ⟨[0xD800,44,0xDC00],by decide⟩
  bodyParse := ⟨[10,0xD800,10],by decide⟩
  full := ⟨kind.head ++ [32,97,110,111,110,121,109,111,117,115,40,
    0xD800,44,0xDC00,10,41,32,123,10,0xD800,10,125],by cases kind <;> decide⟩
  joined_eq := rfl
  body_eq := rfl
  full_eq := by cases kind <;> rfl

theorem lossless (kind : DynamicKind) :
    UTF16.codePointsToString (UTF16.stringToCodePoints (isolated kind).full) =
      some (isolated kind).full := UTF16.codePoints_roundtrip _

variable {δ : Dispatch} {h h' : Heap} {r : Realm} {err : Abrupt}

theorem object_arguments (kind : DynamicKind) (ctor : ObjectId) (nt : Option ObjectId)
    (opts : ScriptSyntax.Options) (a b : ObjectId) (firstText : δ.host.codeForEval h a = some hi)
    (secondText : δ.host.codeForEval h b = some lo)
    (denial : Runs δ h (δ.host.ensureCompile
      ⟨r,[hi,lo],hi,(isolated kind).full,.function,[.object a,.object b],.object a⟩)
      h' (.error err))
    (valid : Host.normalOrThrow (α := Unit) (.error err) = true) :
    Runs δ h (constructor kind r ctor nt [.object a,.object b,.object a] opts) h' (.error err) :=
  constructor_denied (src := isolated kind) (xs := [.object a,.object b]) (v := .object a)
    (.cons (host_string firstText) (.cons (host_string secondText) .nil))
    (host_string firstText) denial valid

theorem eval_unchanged (obj : ObjectId) (direct strict : Bool) (opts : ScriptSyntax.Options)
    (noText : δ.host.codeForEval h obj = none) :
    Runs δ h (performEval r (.object obj) (direct && strict) direct opts) h (.ok (.object obj)) := by
  apply eval_no_code
  refine .step .codeForEval ?_
  rw [noText]
  exact .done

theorem eval_object_denied (obj : ObjectId) (text : JSString) (direct strict : Bool)
    (opts : ScriptSyntax.Options) (code : δ.host.codeForEval h obj = some text)
    (denial : Runs δ h (δ.host.ensureCompile
      ⟨r,[],text,text,if direct then .direct else .indirect,[],.object obj⟩) h' (.error err))
    (valid : Host.normalOrThrow (α := Unit) (.error err) = true) :
    Runs δ h (performEval r (.object obj) (direct && strict) direct opts) h' (.error err) := by
  refine eval_denied (mid := h) (text := text) ?_ denial valid
  refine .step .codeForEval ?_
  rw [code]
  exact .done

namespace Catch
open Checks.SourceSuccess.Catch (legacy tokens statement)

def params (kind : DynamicKind) : Parse {} .FormalParameters kind.parameterFlags [] :=
  Derivation.call (part := []) (ts := []) (r := ⟨[],[],.always⟩)
    (.head _) (by simp) .done rfl .done

/-- Each grammar carries its own Yield and Await flags through the body. -/
def body (kind : DynamicKind) : Parse {} kind.bodyGoal kind.bodyFlags tokens := by
  cases kind
  all_goals firstRule tokens
  case' generator => firstRule tokens
  case' asynchronous => firstRule tokens
  case' asyncGenerator => firstRule tokens
  all_goals
    firstRule tokens
    refine .take ?_
    iterate 2 firstRule tokens
    exact statement

def nextParse : Program α → Option NT
  | .step (.parse _ goal _ _) _ => some goal
  | _ => none

theorem advances (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (s : JSString)
    (p b : Node) (opts : ScriptSyntax.Options) (sloppy : hasUseStrictDirective b = false)
    (valid : checkTree {annexB := r.browser} (sourceFeatures r opts) b = .ok ())
    (labels : validLabelsFor {annexB := r.browser} b = true)
    (translated : checkTranslation (ScriptSyntax.translateBody r {annexB := r.browser} opts b) = .done ()) :
    nextParse (afterBody kind r ctor s p b opts) = some kind.expressionGoal := by
  unfold afterBody
  simp only [sloppy,valid,labels,translated,ite_true]
  split <;> rfl

/-- In a non-browser realm the catch-variable extension changes whether
the constructor asks for the final independent expression parse. -/
theorem body_stage (kind : DynamicKind) (r : Realm) (ctor : ObjectId) (source : JSString) :
    let realm := {r with browser := false}
    let p := root (params kind)
    let b := root (body kind)
    afterBody kind realm ctor source p b = .raise .syntaxError ∧
    nextParse (afterBody kind realm ctor source p b legacy) = some kind.expressionGoal := by
  intro realm p b
  constructor
  · apply body_error
    cases kind <;> rfl
  · apply advances
    all_goals cases kind <;> rfl

def source (kind : DynamicKind) : JSString :=
  ⟨kind.assemble JSString.empty (lit "\ntry{}catch(x){var x;}\n"),by cases kind <;> decide⟩

def slots (kind : DynamicKind) (r : Realm) : FunctionSlots :=
  {sourceText := UTF16.stringToCodePoints (source kind), params := root (params kind),
   code := root (body kind), strict := false, thisMode := .global, scope := r.globalEnv,
   privateEnv := none, origin := none, asynchronous := asyncMode kind}

/-- The same extension is used when re-translating the stored fragments
to execute the function. -/
theorem stored_body (kind : DynamicKind) (r : Realm) :
    let realm := {r with browser := false}
    compileFunction realm (slots kind realm) {} = .error .syntaxError ∧
    (compileFunction realm (slots kind realm) legacy).toOption.isSome = true := by
  cases kind <;> exact ⟨rfl,rfl⟩

end Catch

namespace CallTarget
open Checks.ClassSyntax (eqToken lp rp)
open Checks.ParameterErrors (bindingX)
open Checks.PatternAudit (thisT thisRhs)
open Checks.CallAudit (evalToken evalCall)

def tokens := [x,eqToken,evalToken,lp,rp,eqToken,thisT]

/-- FormalParameters for `x=eval()=this`, with the grammar arguments
selected by the constructor. The cover is refined as an ordinary call. -/
def parsed (kind : DynamicKind) : Parse {} .FormalParameters kind.parameterFlags tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  iterate 4 firstRule tokens
  refine bindingX (rest := [eqToken,evalToken,lp,rp,eqToken,thisT]) (.take ?_)
  firstRule [eqToken,evalToken,lp,rp,eqToken,thisT]
  refine .word rfl ?_
  refine Derivation.call (part := [evalToken,lp,rp,eqToken,thisT]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl .done
  exact evalCall (rest := [eqToken,thisT]) (.word rfl (thisRhs (rest := []) .done))

def tree (kind : DynamicKind) := normalizeEquivalentCovers (root (parsed kind))
def legacy : ScriptSyntax.Options := {legacyCallTargets := true}

theorem parameter_options (kind : DynamicKind) (r : Realm) :
    let realm := {r with browser := false}
    checkParameterFragment (sourceFeatures realm {}) (tree kind) = .error .syntaxError ∧
    checkParameterFragment (sourceFeatures realm legacy) (tree kind) = .ok () ∧
    checkTree {strict := true} (sourceFeatures realm legacy) (tree kind) = .error .syntaxError := by
  cases kind <;> exact ⟨rfl,rfl,rfl⟩

theorem parameter_translation (kind : DynamicKind) (r : Realm) :
    let realm := {r with browser := false}
    ScriptSyntax.translateBody realm {} {} (tree kind) = .error .syntaxError ∧
    (ScriptSyntax.translateBody realm {} legacy (tree kind)).toOption.isSome = true := by
  cases kind <;> exact ⟨rfl,rfl⟩

end CallTarget

end Checks.DynamicAudit
