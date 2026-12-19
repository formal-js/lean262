import Ecma262.Runtime.ExpressionCoverage.Classes.Fields.Declarations
import Checks.ClassSupport
import Checks.AtomSupport
import Checks.PatternAudit

namespace Checks.ClassFieldSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.ExpressionCoverage
open Checks.ClassSyntax (MatchNT keyword left right privateField privateX staticWord eqToken semi
  singleton appendElement scriptDerivation atPath xName)
open Checks.ClassSupport (classPath accepted)
open Checks.PatternAudit (thisRhs thisT lb rb rhs)
open Checks.AtomSupport (input_of_parse context valid)
open LoopAudit ReferenceRecords

set_option maxHeartbeats 2300000
set_option maxRecDepth 16384

def secret : Parse {} .ClassElement [] [privateX,semi] := privateField (rest := []) .done

theorem private_placement (r : Realm) (path : List Nat) :
    let ctx := ExpressionCoverage.Classes.strict (context r false)
    let x := ASI.restoreSpans [] (root secret)
    ∃ y flag name init, ExpressionCoverage.Classes.Fields.Placement ctx x path y flag name init ∧
      flag = false ∧ init = none := by
  let ctx := ExpressionCoverage.Classes.strict (context r false)
  have p := input_of_parse (ctx := ctx) secret [] (valid rfl rfl)
  have ready : ExpressionCoverage.Classes.Fields.Ready ctx (ASI.restoreSpans [] (root secret)) := by
    intro y loc sub
    have hit := loc.position.contains sub.tag
    have absent : (ASI.restoreSpans [] (root secret)).contains .AssignmentExpression = false := rfl
    exact (Bool.noConfusion (absent.symm.trans hit))
  obtain ⟨y,flag,name,init,cert⟩ := ExpressionCoverage.Classes.Fields.placement p ⟨_,.head _,rfl⟩ ready path
  have instanceField : flag = false := cert.flag.symm
  have built := cert.elements
  rw [instanceField] at built
  let x := ASI.restoreSpans [] (root secret)
  have expected : Objects.Gives ctx path x (.elements
      [⟨x,.field (.privateIdentifier xName) none (0::path)⟩]) := rfl
  have eq := Except.ok.inj (expected.symm.trans built)
  cases eq
  exact ⟨_,_,_,_,cert,instanceField,rfl⟩

def keyTokens := [lb,thisT,rb]
def initTokens := [eqToken,thisT]
def fieldTokens := keyTokens ++ initTokens
def elementTokens := staticWord :: (fieldTokens ++ [semi])

def computedKey : MatchNT .ClassElementName keyTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := keyTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := keyTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule keyTokens leaving rest
  exact .word (t := lb) rfl (thisRhs (rest := rb::rest) (.word rfl .done))

def initializer : MatchNT .Initializer initTokens := by
  intro ρ args rest out body next
  exact Derivation.call (part := initTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := eqToken) rfl (thisRhs (rest := rest) .done)) rfl next

def computed : MatchNT .FieldDefinition fieldTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := fieldTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact computedKey (rest := initTokens ++ rest) (.take (initializer (rest := rest) .done))

def staticComputed : MatchNT .ClassElement elementTokens := by
  intro ρ args rest out body next
  exact Derivation.call (part := elementTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (.word (t := staticWord) rfl (computed (rest := semi :: rest) (.word rfl .done))) rfl next

def combined := scriptDerivation (appendElement (singleton privateField) staticComputed)
def decl := atPath (root combined) classPath
def second := atPath (root combined) Checks.ClassSyntax.secondPath
def initSite := atPath (root combined) (1::1::Checks.ClassSyntax.secondPath)

theorem checked_shape :
    ExpressionCoverage.Classes.Region.clean decl = true ∧ isStatic second = true ∧
    SourceCode.check .script {} (root combined) = .ok () ∧
    ExpressionCoverage.Classes.Region.clean (atPath (root Checks.ClassSyntax.mixedScript) classPath) = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem static_path (r : Realm) (path : List Nat) :
    let key := IR.MethodKey.property (.computed rhs.code)
    let member := IR.Member.field key (some initSite) (1::path)
    compile r {} second path {strict := true} false = .ok (.elements [⟨second,member⟩]) ∧
      compile r {} initSite (1::1::path) {strict := true} false = .ok (.expr rhs) := by
  exact ⟨rfl,rfl⟩

theorem accepted_site {r : Realm} {opts : ScriptSyntax.Options} {s : StatementAudit.Site} {n y : Node}
    (ok : SourceCode.Accepted .script (sourceFeatures r opts) src n)
    (req : StatementAudit.Request r n y s .ClassDeclaration) (leaf : s.tree = decl) :
    StatementAudit.Local r opts (StatementAudit.config r (StatementAudit.base r) n) y s :=
  ExpressionCoverage.Classes.Fields.local_fields ok req rfl (by rw [leaf]; exact checked_shape.1)

/-- A second derivation exercises the anonymous class branch of
NamedEvaluation and its private name. -/
def nestedTokens := [keyword,left,right]

def nested : MatchNT .AssignmentExpression nestedTokens := by
  intro ρ args rest out body next
  refine Derivation.call (part := nestedTokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 18 prefixRule nestedTokens leaving rest
  refine Derivation.call (part := nestedTokens) (ts := rest)
    (r := ⟨[],[.call .ClassExpression [.pass .Yield,.pass .Await]],.always⟩)
    (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) (by simp) ?_ rfl .done
  prefixRule nestedTokens leaving rest
  refine .word (t := keyword) rfl (.skip ?_)
  exact Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.skip (.word rfl .done)))) rfl .done

def privateNested : Parse {} .FieldDefinition [] (privateX::eqToken::nestedTokens) := by
  firstRule (privateX::eqToken::nestedTokens)
  refine Derivation.call (part := [privateX]) (ts := eqToken::nestedTokens) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.token ?_ .done) rfl (.take ?_)
  · refine Derivation.call (part := input privateX.text) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [35]) (ts := input [120]) rfl ?_) rfl .done
    exact Checks.ASI.SourceCheck.letter 120 rfl .done
  · exact Derivation.call (part := eqToken::nestedTokens) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.word (t := eqToken) rfl (nested (rest := []) .done)) rfl .done

def nestedCode := atPath (root privateNested) [1]
def nestedClass (browser : Bool) : Runtime.ClassSyntax :=
  ⟨sourceText nestedTokens,none,[],{annexB := browser}⟩

/-- The lowered nested class. -/
def nestedExpr (browser : Bool) : Runtime.Syntax.Expr :=
  classExpression (sourceText nestedTokens) none [] {annexB := browser} none

theorem private_nested (r : Realm) (active : ExecutionContext) (env : EnvId) (stack : ContextStack)
    (name : PrivateName) (fn : ObjectId) (δ : Dispatch) (path : List Nat) :
    let slots := ExpressionCoverage.Classes.Fields.slotsFor nestedCode path {} active env stack (.inr name)
    let compiled := ClassAudit.fieldCode r [] (.inr name) (nestedExpr r.browser)
    compile r {} (root privateNested) path {strict := true} false =
      .ok (.member (.field (.privateIdentifier xName) (some nestedCode) path)) ∧
    compileFunction r slots {} = .ok compiled ∧
    run δ (evaluateFunctionBody r fn slots compiled []) =
      run δ (classExpressionEvaluation (nestedClass r.browser) none (some (.inr name))) := by
  refine ⟨rfl,?_,ClassAudit.run_initializer_body [] rfl⟩
  apply ClassAudit.compile_initializer rfl rfl
  simp only [FunctionSlots.config,ExpressionCoverage.Classes.Fields.slotsFor,
    ClassAudit.synthetic,Bool.or_false]
  rfl

#guard accepted "class C { #x; static [this] = this; }"
#guard accepted "class C { #x = class {}; }"
#guard !accepted "class C { static prototype; }"
#guard !accepted "class C { #x; static #x; }"

end Checks.ClassFieldSupport
