module

public import Ecma262.Runtime.ObjectLiteralAudit.Execution
public import Ecma262.Runtime.GeneratorCreate

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectLiteralAudit
open ReferenceRecords
open ArgumentAudit (followed_assoc followed_done)

inductive Kind where
  | standard (kind : MethodKind)
  | generator

def Kind.implementation (tree : OrdinaryFunctionSyntax) (name : LiteralName) :
    Kind → ObjectId → Program Unit
  | .standard kind => defineObjectLiteralMethod tree name kind
  | .generator => defineObjectLiteralGeneratorMethod tree name

def Kind.proto (r : Realm) (tree : OrdinaryFunctionSyntax) : Kind → ObjectId
  | .standard .asynchronous => r.asyncFunctionProto
  | .generator => r.generatorFunctionProto tree.asynchronous
  | _ => r.functionProto

def Kind.async (tree : OrdinaryFunctionSyntax) : Kind → Bool
  | .standard .asynchronous => true
  | .generator => tree.asynchronous
  | _ => false

def Kind.params (tree : OrdinaryFunctionSyntax) : Kind → Grammar.Node
  | .standard .getter => emptyMethodParams
  | _ => tree.params

def Kind.pre : Kind → Option JSString
  | .standard .getter => some (lit "get")
  | .standard .setter => some (lit "set")
  | _ => none

def Kind.descriptor (fn : ObjectId) : Kind → Descriptor
  | .standard .getter => ⟨.accessor (some (some fn)) none,some true,some true⟩
  | .standard .setter => ⟨.accessor none (some (some fn)),some true,some true⟩
  | _ => ⟨.data (some (.object fn)) (some true),some true,some true⟩

def create (kind : Kind) (tree : OrdinaryFunctionSyntax) (ctx : ExecutionContext)
    (env : EnvId) : Program ObjectId :=
  ordinaryFunctionCreate (kind.proto ctx.realm tree) tree.source (kind.params tree) tree.body
    tree.strict false env ctx.privateEnv (kind.async tree) (some tree.path) tree.sourceFlags

def setup (kind : Kind) (tree : OrdinaryFunctionSyntax) (ctx : ExecutionContext) (fn : ObjectId) :
    Program Unit :=
  match kind with
  | .generator => setGeneratorPrototype ctx.realm fn tree.asynchronous
  | .standard _ => .done ()

/-- The property key runs before the lexical and private environments
are read. A generator's prototype object is installed between naming the
closure and publishing it to the object. Accessors omit the opposite field. -/
def methodProgram (kind : Kind) (tree : OrdinaryFunctionSyntax) (name : LiteralName)
    (home : ObjectId) : Program Unit := do
  let k ← name.eval
  let ctx ← currentContext
  let env ← required ctx.lexical
  let fn ← create kind tree ctx env
  makeMethod fn home
  setFunctionName fn (.inl k) kind.pre
  setup kind tree ctx fn
  definePropertyOrThrow home k (kind.descriptor fn)
  return ()

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem public_method (kind : Kind) (tree : OrdinaryFunctionSyntax) (name : LiteralName)
    (home : ObjectId) :
    kind.implementation tree name home = methodProgram kind tree name home := by
  rcases kind with (_|_|_|_)|_
  all_goals
    simp only [Kind.implementation,defineObjectLiteralMethod,defineObjectLiteralGeneratorMethod,
      methodDefinitionEvaluation,generatorMethodDefinitionEvaluation,defineMethod,createMethodClosure,
      installDataMethod,installAccessorMethod,MethodName.evaluate,Bind.bind,Program.bind_assoc,pure,
      nameGeneratorClosure,methodProgram,setup,Ecma262.Runtime.Program.done_bind,defineMethodProperty]
    rfl


def publish (δ : Dispatch) (kind : Kind) (home : ObjectId) (key : Key) (fn : ObjectId) :
    Effect Unit :=
  followed (method δ home (.defineOwn key (kind.descriptor fn))) fun accepted =>
    if accepted then success () else ReferenceRecords.failure .typeError

def prepared (δ : Dispatch) (kind : Kind) (tree : OrdinaryFunctionSyntax) (home : ObjectId)
    (k : Key) (ctx : ExecutionContext) (env : EnvId) : Effect Unit :=
  followed (run δ (create kind tree ctx env)) fun fn =>
  followed (run δ (makeMethod fn home)) fun _ =>
  followed (run δ (setFunctionName fn (.inl k) kind.pre)) fun _ =>
  followed (run δ (setup kind tree ctx fn)) fun _ =>
    publish δ kind home k fn

def methodEffect (δ : Dispatch) (kind : Kind) (tree : OrdinaryFunctionSyntax)
    (name : LiteralName) (home : ObjectId) : Effect Unit :=
  followed (run δ name.eval) fun k h final out =>
    ∃ ctx env, h.contexts.head? = some ctx ∧ ctx.lexical = some env ∧
      prepared δ kind tree home k ctx env h final out

variable {δ : Dispatch} {kind : Kind} {tree : OrdinaryFunctionSyntax}
    {name : LiteralName} {home : ObjectId}

theorem run_publish (fn : ObjectId) (k : Key) :
    run δ (definePropertyOrThrow home k (kind.descriptor fn)) =
      publish δ kind home k fn := by
  simp only [definePropertyOrThrow,checkSuccess,Bind.bind,run_bind,run_invoke,publish]
  congr 1
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

theorem run_method :
    run δ (kind.implementation tree name home) = methodEffect δ kind tree name home := by
  rw [public_method]
  simp only [methodProgram,Bind.bind,methodEffect]
  rw [run_bind]
  congr 1
  funext k h final out
  apply propext
  change Runs δ _ _ _ _ ↔ _
  rw [EnvironmentRecords.context_iff]
  apply exists_congr
  intro ctx
  simp only [EnvironmentRecords.required_iff]
  rw [← exists_and_left]
  apply exists_congr
  intro env
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  change run δ _ _ _ _ ↔ _
  simp only [run_bind,run_publish,pure,run_done,Ecma262.Runtime.ReferenceRecords.followed_success_unit,prepared]

end Ecma262.Runtime.ObjectLiteralAudit
