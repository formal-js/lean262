import Ecma262.Runtime.ExpressionCoverage.Classes.Methods
import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Declarations
import Checks.ObjectMethodReturns
import Checks.ClassSupport

namespace Checks.ClassMethods
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open Ecma262.Runtime.ExpressionCoverage.Classes.Methods
open Checks.ClassSyntax (MatchNT left right lp rp privateX xName atPath staticWord semi
  explicitCtor singleton appendElement scriptDerivation)
open Checks.ClassSupport (accepted)
open Checks.MethodDefinitionAudit (asyncT star privateKey params property)
open Checks.ObjectMethodReturns (ordinary getter setter asynchronous generator asyncGen standalone)
open Checks.SimpleAudit (ret)
open Checks.SwitchAudit (spaced)
open Checks.ArrowReturns (body value)
open Checks.AtomSupport (input_of_parse context valid)
open LoopAudit ReferenceRecords

set_option maxHeartbeats 3100000
set_option maxRecDepth 16384

def tree (m : Node) (params body : Node) (asyncMode : Bool) (path : List Nat) :
    OrdinaryFunctionSyntax :=
  ⟨sourceText m.span,params,body,true,asyncMode,path,{}⟩

/-- Exact outputs for all six MethodDefinition productions with a single
return. The three chain productions preserve the outer method's site. -/
theorem method_outputs (r : Realm) (path : List Nat) :
    let build (m : Node) := compile r {} m path {strict := true} false
    build (root ordinary) = .ok (.member (.method (tree (root ordinary)
      (atPath (root ordinary) [2]) (atPath (root ordinary) [5]) false path) property .ordinary)) ∧
    build (root getter) = .ok (.member (.method (tree (root getter)
      emptyMethodParams (atPath (root getter) [5]) false path) property .getter)) ∧
    build (root setter) = .ok (.member (.method (tree (root setter)
      (atPath (root setter) [3]) (atPath (root setter) [6]) false path) property .setter)) ∧
    build (root asynchronous) = .ok (.member (.method (tree (root asynchronous)
      (atPath (root asynchronous) [3,0]) (atPath (root asynchronous) [6,0]) true path)
        property .asynchronous)) ∧
    build (root generator) = .ok (.member (.generatorMethod (tree (root generator)
      (atPath (root generator) [3,0]) (atPath (root generator) [6,0]) false path) property)) ∧
    build (root asyncGen) = .ok (.member (.generatorMethod (tree (root asyncGen)
      (atPath (root asyncGen) [4,0]) (atPath (root asyncGen) [7,0]) true path) property)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def spacedAsync : Token := {asyncT with leading := [32]}
def tokens := [spacedAsync,star,privateX,lp,rp,left,ret,spaced,semi,right]

def privateAsync : MatchNT .MethodDefinition tokens := by
  intro ρ args rest out rhs next
  refine Derivation.call (part := tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl next
  prefixRule tokens leaving rest
  refine .word (t := spacedAsync) rfl (.noLT rfl (.word (t := star) rfl
    (privateKey (rest := lp::rp::left::ret::spaced::semi::right::rest)
      (.word rfl (params (.word rfl (.word rfl ?_)))))))
  exact Derivation.call (part := [ret,spaced,semi]) (ts := right::rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (body value (rest := right::rest) .done) rfl (.word rfl .done)

def staticAsync : MatchNT .ClassElement (staticWord::tokens) := by
  intro ρ args rest out rhs next
  exact Derivation.call (part := staticWord::tokens) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word (t := staticWord) rfl (privateAsync (rest := rest) .done)) rfl next

def program := scriptDerivation (appendElement (singleton explicitCtor) staticAsync)
def decl := atPath (root program) Checks.ClassSupport.classPath
def first := atPath (root program) Checks.ClassSyntax.firstPath
def second := atPath (root program) Checks.ClassSyntax.secondPath
def privateNode := atPath (root program) (1::Checks.ClassSyntax.secondPath)
def fieldName := IR.MethodKey.privateIdentifier xName
def staticCode (path : List Nat) := tree privateNode (atPath privateNode [4,0])
  (atPath privateNode [7,0]) true (1::path)

theorem static_output (r : Realm) (path : List Nat) (δ : Dispatch) (proto ctor : ObjectId) :
    let item := IR.ClassElement.mk second (.generatorMethod (staticCode path) fieldName)
    compile r {} second path {strict := true} false = .ok (.elements [item]) ∧
    ClassAudit.step δ {} proto ctor (item.denote r) = followed
      (MethodDefinitionAudit.effect δ .asyncGenerator (staticCode path) (fieldName.denote r) ctor false)
      (fun answer => success (.ofMethod answer)) := by
  refine ⟨rfl,?_⟩
  rw [ClassAudit.step,← ClassAudit.run_element]
  exact MethodDefinitionAudit.run_class (k := .asyncGenerator) fieldName r

theorem access :
    SourceCode.check .script {} (root program) = .ok () ∧
    constructorMethod decl = some first ∧ nonConstructorElements decl = [second] ∧
    isStatic second = true ∧ classElementKind second = .nonConstructorMethod ∧
    ObjectMethods.Returns.plain privateNode = true ∧ privateBoundIdentifiers privateNode = [xName] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def ctorMethod := atPath (root program) (0::Checks.ClassSyntax.firstPath)
def ctorName : IR.MethodKey := .property (.text (lit "constructor"))
def ctorCode (browser : Bool) : OrdinaryFunctionSyntax :=
  {tree ctorMethod (atPath ctorMethod [2]) (atPath ctorMethod [5]) false
    (0::Checks.ClassSyntax.firstPath) with sourceFlags := {annexB := browser}}

def classCode (browser : Bool) : Checks.ClassSyntax.Lowered :=
  ⟨sourceText decl.span,[
    ⟨first,.method (ctorCode browser) ctorName .ordinary⟩,
    ⟨second,.generatorMethod
      {staticCode Checks.ClassSyntax.secondPath with sourceFlags := {annexB := browser}} fieldName⟩],
    {annexB := browser}⟩

theorem full_script (r : Realm) :
    ScriptSyntax.translatedScript r {} {} (root program) =
      .ok (Checks.ClassSyntax.declared (classCode r.browser)) := by rfl

theorem constructor_output (r : Realm) (δ : Dispatch) (proto parent : ObjectId)
    (name : Key ⊕ PrivateName) :
    run δ (ClassDefinition.createConstructor r ((classCode r.browser).denote r) name proto parent) =
      followed (followed (MethodDefinitionAudit.constructorMethod δ (ctorCode r.browser)
          (ctorName.denote r) proto parent) fun info =>
        followed (run δ (makeClassConstructor info.closure)) fun _ =>
        followed (run δ (setFunctionName info.closure name)) fun _ =>
        success info.closure)
        (fun ctor => ClassAudit.finalize δ r ((classCode r.browser).denote r) proto ctor) := by
  have choice : ClassDefinition.constructor ((classCode r.browser).denote r) =
      some ⟨first,.method (ctorCode r.browser) (ctorName.denote r) .ordinary⟩ := rfl
  rw [ClassAudit.run_create,ClassAudit.constructorEffect,choice,MethodDefinitionAudit.constructor_choice]

def parsed : Parse {} .MethodDefinition [] tokens := privateAsync (rest := []) .done

theorem keys_of_children {ctx : Context} {x : Node} (all : x.children.all core = true) :
    ExpressionCoverage.Classes.Fields.Ready ctx x := by
  intro y loc
  obtain ⟨path,found⟩ := loc.position
  cases path with
  | nil =>
    cases found
    exact (Nat.lt_irrefl _ loc.smaller).elim
  | cons i rest =>
    cases slot : x.children[i]? <;> simp [AnnexC.occurrence,slot] at found
    exact core_typed (List.all_eq_true.mp all _ (List.mem_of_getElem? slot))
      ⟨rest,found⟩ (by decide) (by decide)

def generatorInfo : ScriptSyntax.Piece → Option (Bool × IR.MethodKey)
  | .member (.generatorMethod code name) => some (code.asynchronous,name)
  | _ => none

private theorem info {k : Runtime.MethodDefinitionAudit.Kind} {n : Node}
    {p : Runtime.MethodDefinitionAudit.Parts} {path : List Nat} {name : IR.MethodKey} {cfg : Config}
    (eq : generatorInfo (.member (k.member (p.tree cfg k n path) name)) = some (true,fieldName)) :
    k = .asyncGenerator ∧ name = fieldName := by
  cases k <;> simp [generatorInfo,Runtime.MethodDefinitionAudit.Kind.member,
    Runtime.MethodDefinitionAudit.Kind.standard,Runtime.MethodDefinitionAudit.Parts.tree,
    Runtime.MethodDefinitionAudit.Kind.asyncMode] at eq
  exact ⟨rfl,eq⟩

theorem generated_private (r : Realm) (path : List Nat) :
    let x := ASI.restoreSpans [] (root parsed)
    ∃ k core p name, Certificate (context r true) x path k core p name ∧
      k = .asyncGenerator ∧ name = fieldName := by
  let x := ASI.restoreSpans [] (root parsed)
  have src := input_of_parse (ctx := context r true) parsed [] (valid rfl rfl)
  have support : Objects.Method (context r true) x :=
    standalone src rfl rfl rfl (fun _ => ⟨trivial,trivial⟩)
  obtain ⟨k,c,p,name,cert⟩ := build src (keys_of_children rfl) support path
  obtain ⟨a,b⟩ : k = .asyncGenerator ∧ name = fieldName := by
    have done := cert.compiled
    have expected : Objects.Gives (context r true) path x (.member (.generatorMethod
      (tree x (atPath x [4,0]) (atPath x [7,0]) true path) fieldName)) := rfl
    have eq := Except.ok.inj (done.symm.trans expected)
    exact info (congrArg generatorInfo eq)
  exact ⟨k,c,p,name,cert,a,b⟩

#guard accepted "class C { constructor() {} static async*#x() { return false; } }"
#guard accepted "class C { get #x(){return this;} set #x(v){return;} static constructor(){} }"
#guard accepted "class C extends B { constructor(){return super();} [this](){return super.x;} }"
#guard !accepted "class C { constructor(){return super();} }"
#guard !accepted "class C { static constructor(){return super();} }"
#guard !accepted "class C { *constructor(){} }"
#guard !accepted "class C { get #x(){} static set #x(v){} }"

end Checks.ClassMethods
