module

public import Ecma262.Runtime.ClassAudit.Construction
public import Ecma262.Runtime.ClassAudit.Heritage

@[expose] public section

namespace Ecma262.Runtime.ClassAudit
open ClassDefinition ReferenceRecords
open ArgumentAudit (inspect)

def ifBound (binding : Option JSString) (f : JSString → Effect Unit) : Effect Unit :=
  match binding with | none => success () | some id => f id

/-- Constructor creation and element evaluation share the class lexical
scope. Binding initialization and static execution run after its exit,
but still inside the private environment of this class. -/
def inside (δ : Dispatch) (r : Realm) (tree : ClassSyntax) (binding : Option JSString)
    (name : Key ⊕ PrivateName) (env : EnvId) (privateEnv : PrivateEnv)
    (proto parent : ObjectId) : Effect ObjectId :=
  privateScopeEffect privateEnv <|
    followed (lexical env <|
      followed (constructorEffect δ r tree name proto parent) fun ctor =>
      followed (collect δ tree.sourceFlags proto ctor (nonConstructors tree) {}) fun els =>
      success (ctor,els)) fun pair =>
    followed (ifBound binding fun id => run δ (initializeBinding env id (.object pair.1))) fun _ =>
    followed (initializeClass δ r pair.1 pair.2) fun _ =>
    success pair.1

def definition (δ : Dispatch) (tree : ClassSyntax) (binding : Option JSString)
    (name : Key ⊕ PrivateName) : Effect ObjectId :=
  followed current fun outer =>
  followed (LoopAudit.allocateEnv outer.lexical) fun env =>
  followed (ifBound binding fun id => run δ (createBinding env id (.immutableBinding true))) fun _ =>
  followed (run δ (privateScope outer.privateEnv tree)) fun priv =>
  followed (heritage δ outer.realm env tree.heritage) fun parents =>
  followed (allocate (ordinaryWithSlots parents.prototype [])) fun proto =>
  inside δ outer.realm tree binding name env priv proto parents.constructor

variable {δ : Dispatch} (tree : ClassSyntax) (binding : Option JSString)

theorem run_definition (name : Key ⊕ PrivateName) :
    run δ (classDefinitionEvaluation tree binding name) = definition δ tree binding name := by
  cases binding <;> simp only [classDefinitionEvaluation,definition,inside,ifBound,Bind.bind,pure,
    run_bind,run_current,LoopAudit.run_allocate,run_done,followed_success,run_parents,
    ordinaryObjectCreate,ordinaryObjectCreateWithSlots,run_alloc,run_private,run_lexical,
    run_create,run_elements,run_initializeClass]


def bound (δ : Dispatch) (tree : ClassSyntax) (binding : Option JSString) : Effect ObjectId :=
  followed (definition δ tree binding (.inl (.str (binding.getD Grammar.moduleDefault)))) fun ctor =>
  followed (ifBound binding fun id =>
    followed current fun ctx =>
    run δ (initializeBoundName ctx.realm true id (.object ctor) ctx.lexical)) fun _ =>
  success ctor

theorem run_bound :
    run δ (bindingClassDeclarationEvaluation tree binding) = bound δ tree binding := by
  cases binding <;> simp only [bindingClassDeclarationEvaluation,bound,ifBound,Bind.bind,pure,
    run_bind,run_definition,run_current,run_done,followed_success,ArgumentAudit.followed_assoc]

def declaration (δ : Dispatch) (r : Realm) (tree : ClassSyntax) (binding : Option JSString) :
    Effect Completion :=
  inspect (followed (bound δ tree binding) fun ctor =>
    followed (if binding.isNone then
        followed current fun ctx =>
        run δ (initializeBoundName r true Grammar.syntheticDefault (.object ctor) ctx.lexical)
      else success ()) fun _ => success (.normal none)) (LoopAudit.reify r)

theorem run_declaration (r : Realm) :
    run δ (classDeclarationEvaluation r tree binding) = declaration δ r tree binding := by
  cases binding <;> simp only [classDeclarationEvaluation,declaration,LoopAudit.run_completed,
    Bind.bind,pure,run_bind,run_bound,run_current,run_done,followed_success,
    Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,ite_true,ArgumentAudit.followed_assoc]

def expression (δ : Dispatch) (tree : ClassSyntax) (binding : Option JSString)
    (inferred : Option (Key ⊕ PrivateName)) : Effect Value :=
  let name := match binding with
    | some id => Sum.inl (.str id)
    | none => inferred.getD (.inl (.str JSString.empty))
  followed (definition δ tree binding name) fun ctor => success (.object ctor)

theorem run_expression (inferred : Option (Key ⊕ PrivateName)) :
    run δ (classExpressionEvaluation tree binding inferred) = expression δ tree binding inferred := by
  cases binding <;> simp only [classExpressionEvaluation,expression,Bind.bind,pure,run_bind,
    run_definition,run_done]

end Ecma262.Runtime.ClassAudit
