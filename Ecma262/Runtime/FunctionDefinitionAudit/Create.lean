module

public import Ecma262.Runtime.ParameterAudit.Length

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar
variable {initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h final : Heap} {ctx : ExecutionContext} {out : Outcome ObjectId}

def slots (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax) (lexical : Bool)
    (env : EnvId) (priv : Option PrivateEnv) : FunctionSlots :=
  {sourceFlags := t.sourceFlags, sourceText := t.source, params := t.params, code := t.body,
   strict := t.strict, thisMode := if lexical then .lexical else if t.strict then .strict else .global,
   scope := env, privateEnv := priv, origin := getActiveScriptOrModule h.contexts,
   asynchronous := t.asynchronous, site := ⟨ctx.templateRoot,t.path⟩}

def freshCell (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (proto : ObjectId) (lexical : Bool) (env : EnvId) (priv : Option PrivateEnv) : Cell :=
  {base := Ordinary.create (some proto), realm := some ctx.realm, callable := true,
   flavor := .function (slots h ctx t lexical env priv)}

def functionCell (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (proto : ObjectId) (lexical : Bool) (env : EnvId) (priv : Option PrivateEnv) : Cell :=
  let cell := freshCell h ctx t proto lexical env priv
  let desc : Property :=
    ⟨.data (.number (Number.ofInt (expectedArgumentCount t.params))) false,false,true⟩
  {cell with base := cell.base.put lengthKey desc}

/-- Retain both changes to the heap, including their effects on the
enumeration records. -/
def created (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (proto : ObjectId) (lexical : Bool) (env : EnvId) (priv : Option PrivateEnv)
    (fn : ObjectId) : Heap :=
  (h.set fn (freshCell h ctx t proto lexical env priv)).set fn
    (functionCell h ctx t proto lexical env priv)

theorem created_get (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (proto : ObjectId) (lexical : Bool) (env : EnvId) (priv : Option PrivateEnv) (fn : ObjectId) :
    (created h ctx t proto lexical env priv fn).objects fn =
      some (functionCell h ctx t proto lexical env priv) := Heap.get_set ..

theorem create_iff (top : h.contexts.head? = some ctx) (t : OrdinaryFunctionSyntax)
    (proto : ObjectId) (lexical : Bool) (env : EnvId) (priv : Option PrivateEnv) :
    Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate proto t.source t.params t.body t.strict lexical env priv
        t.asynchronous (some t.path) t.sourceFlags) final out ↔
      ∃ fn, h.objects fn = none ∧ final = created h ctx t proto lexical env priv fn ∧
        out = .ok fn := by
  unfold ordinaryFunctionCreate
  erw [EnvironmentRecords.context_iff]
  constructor
  · rintro ⟨_,eq,rest⟩
    cases Option.some.inj (eq.symm.trans top)
    dsimp only [pure,Bind.bind,Program.done,Program.bind] at rest
    cases rest with
    | step exec more =>
      obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence exec
      dsimp only [Program.bind] at more
      obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp more
      obtain ⟨fn,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
      obtain ⟨_,_,length,ret⟩ := Conventions.steps_iff.mp tail
      unfold setFunctionLength definePropertyOrThrow checkSuccess at length
      obtain ⟨_,_,changed,check⟩ := Conventions.steps_iff.mp length
      obtain ⟨cell,body,live,dispatch,update⟩ := Conventions.method_iff.mp changed
      rw [Heap.get_set] at live
      cases live
      simp only [ecmaDispatch,functionBody,ordinaryBody,Option.some.injEq] at dispatch
      cases dispatch
      obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff (Heap.get_set ..) _).mp update
      cases check
      cases ret
      exact ⟨fn,free,rfl,rfl⟩
  · rintro ⟨fn,free,rfl,rfl⟩
    exact ⟨ctx,top,.step .contexts (.step (.alloc free)
      (.step (.invoke (Heap.get_set ..) rfl (.step (.write (Heap.get_set ..)) .done)) .done))⟩

end Ecma262.Runtime.FunctionDefinitionAudit
