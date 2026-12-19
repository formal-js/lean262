module

public import Ecma262.Runtime.ClassAudit.Initialize

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open ReferenceRecords ClassDefinition
open ArgumentAudit (followed_assoc followed_done)

variable {δ : Dispatch} {r : Realm} {proto parent ctor : ObjectId}

def choose (δ : Dispatch) (r : Realm) (name : Key ⊕ PrivateName)
    (proto parent : ObjectId) : Option ClassElementSyntax → Effect ObjectId
  | none =>
    let k := match name with
      | .inl k => k
      | .inr p => Key.str p.description
    run δ (createBuiltinFunction r .defaultClassConstructor 0 k (proto := some (some parent)))
  | some element => match element.member with
    | .method syntaxTree methodName .ordinary =>
      followed (run δ (defineMethod syntaxTree methodName proto (some parent))) fun info =>
      followed (run δ (makeClassConstructor info.closure)) fun _ =>
      followed (run δ (setFunctionName info.closure name)) fun _ =>
      success info.closure
    | _ => unavailable

def recordSource (ctor : ObjectId) (source : Grammar.Source) : Effect Unit :=
  followed (objectSlot ctor) fun cell =>
    match cell.flavor with
    | .function slots =>
      writeSlot ctor {cell with flavor := .function {slots with sourceText := source}}
    | .builtin .defaultClassConstructor => writeSlot ctor {cell with builtinSourceText := some source}
    | _ => unavailable

theorem run_source (source : Grammar.Source) :
    run δ (setSourceText ctor source) = recordSource ctor source := by
  simp only [setSourceText,Bind.bind,run_bind,run_read,recordSource]
  congr 1
  funext cell
  split <;> simp_all only [run_write,run_missing]

def finalize (δ : Dispatch) (r : Realm) (tree : ClassSyntax)
    (proto ctor : ObjectId) : Effect ObjectId :=
  followed (recordSource ctor tree.source) fun _ =>
  followed (run δ (makeConstructor r ctor false (some proto))) fun _ =>
  followed (if tree.heritage.isSome then
    followed (objectSlot ctor) fun cell => writeSlot ctor {cell with constructorKind := .derived}
    else success ()) fun _ =>
  followed (run δ (definePropertyOrThrow proto (key "constructor")
    (dataDescriptor (.object ctor) false))) fun _ =>
  success ctor

def constructorEffect (δ : Dispatch) (r : Realm) (tree : ClassSyntax)
    (name : Key ⊕ PrivateName) (proto parent : ObjectId) : Effect ObjectId :=
  followed (choose δ r name proto parent (constructor tree)) (fun ctor => finalize δ r tree proto ctor)

theorem run_create (tree : ClassSyntax) (name : Key ⊕ PrivateName) :
    run δ (createConstructor r tree name proto parent) =
      constructorEffect δ r tree name proto parent := by

  simp only [createConstructor,constructorEffect,Bind.bind,pure]
  cases constructor tree
  all_goals try (rename_i e; simp only [choose]; cases e.member)
  case' some.method _ _ kind => cases kind
  all_goals simp only [choose,createDefaultClassConstructor,finalize,run_bind,run_source,run_missing,
    defineMethodProperty,Bind.bind,pure,run_done,followed_assoc,followed_success]
  all_goals cases tree.heritage <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    ite_false,ite_true,run_bind,run_done,run_read,run_write,followed_success,followed_assoc]
  all_goals cases name <;> rfl

end Ecma262.Runtime.ClassAudit
