import Ecma262.Runtime.Methods

namespace Checks.Methods
open Ecma262 Ecma262.Runtime Ecma262.Grammar

variable {δ : Dispatch} {h h₁ h₂ : Heap} {ctx : ExecutionContext} {env : EnvId}
  {tree : OrdinaryFunctionSyntax} {name : MethodName} {home fn : ObjectId}
  {k : Key} {p : PrivateName} {enumerable : Bool}

theorem getter_length : expectedArgumentCount emptyMethodParams = 0 := rfl

theorem failed_key (kind : MethodKind) (e : Abrupt) :
    defineObjectLiteralMethod tree ⟨true,.fail e⟩ kind home = .fail e := by cases kind <;> rfl

theorem private_declaration_selects_current_scope (outer : PrivateEnv)
    (top : h.contexts.head? = some ctx)
    (localScope : ctx.privateEnv = some (.scope outer [p])) :
    Runs δ h (MethodName.evaluate (.privateIdentifier p.description)) h (.ok (.inr p)) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,localScope,List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil]
  exact .done

/-- The environment is captured from the state after evaluating the name.
The class constructor prototype, if supplied, overrides the ordinary one. -/
theorem computed_name_before_capture (proto : Option ObjectId) (cell : Cell)
    (computed : Runs δ h name.evaluate h₁ (.ok resolvedKey))
    (top : h₁.contexts.head? = some ctx) (lexical : ctx.lexical = some env)
    (created : Runs δ h₁ (ordinaryFunctionCreate (proto.getD ctx.realm.functionProto)
      tree.source tree.params tree.body tree.strict false env ctx.privateEnv false
      (some tree.path) tree.sourceFlags) h₂ (.ok fn))
    (live : h₂.objects fn = some cell) :
    Runs δ h (defineMethod tree name home proto)
      (h₂.set fn {cell with homeObject := some home}) (.ok ⟨resolvedKey,fn⟩) := by
  apply Runs.bind_normal computed
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,lexical]
  refine .step .resolve ?_
  apply Runs.bind_normal created
  exact .step (.read live) (.step (.write live) .done)

theorem async_home (cell : Cell) (top : h.contexts.head? = some ctx)
    (lexical : ctx.lexical = some env)
    (created : Runs δ h (ordinaryFunctionCreate ctx.realm.asyncFunctionProto
      tree.source tree.params tree.body tree.strict false env ctx.privateEnv true
      (some tree.path) tree.sourceFlags) h₁ (.ok fn))
    (live : h₁.objects fn = some cell) :
    Runs δ h (createMethodClosure tree (.property ⟨false,.done k⟩) home true none)
      (h₁.set fn {cell with homeObject := some home}) (.ok ⟨.inl k,fn⟩) := by
  refine .step .contexts ?_
  simp only [Program.bind,top]
  refine .step .resolve ?_
  simp only [Program.bind,lexical]
  refine .step .resolve ?_
  apply Runs.bind_normal created
  exact .step (.read live) (.step (.write live) .done)

theorem enumerable_data_method
    (made : Runs δ h (defineMethod tree (.property literalName) home) h₁ (.ok ⟨.inl k,fn⟩))
    (named : Runs δ h₁ (setFunctionName fn (.inl k)) h₂ (.ok ()))
    (defined : Executes δ h₂ (.invoke home (.defineOwn k
      ⟨.data (some (.object fn)) (some true),some true,some true⟩)) h₃ (.ok true)) :
    Runs δ h (defineObjectLiteralMethod tree literalName .ordinary home) h₃ (.ok ()) := by
  simp only [defineObjectLiteralMethod,methodDefinitionEvaluation,installDataMethod,bind,Program.bind_assoc]
  apply Runs.bind_normal made
  apply Runs.bind_normal named
  exact .step defined .done

theorem private_method (named : Runs δ h (setFunctionName fn (.inr p)) h₁ (.ok ())) :
    Runs δ h (installDataMethod home ⟨.inr p,fn⟩ enumerable)
      h₁ (.ok (some (p,.method (.object fn)))) := by
  apply Runs.bind_normal named
  exact .done

theorem private_getter
    (named : Runs δ h (setFunctionName fn (.inr p) (some (lit "get"))) h₁ (.ok ())) :
    Runs δ h (installAccessorMethod home ⟨.inr p,fn⟩ false enumerable)
      h₁ (.ok (some (p,.accessor (some fn) none))) := by
  apply Runs.bind_normal named
  exact .done

theorem private_setter
    (named : Runs δ h (setFunctionName fn (.inr p) (some (lit "set"))) h₁ (.ok ())) :
    Runs δ h (installAccessorMethod home ⟨.inr p,fn⟩ true enumerable)
      h₁ (.ok (some (p,.accessor none (some fn)))) := by
  apply Runs.bind_normal named
  exact .done

theorem getter_uses_empty_params
    (made : Runs δ h (createMethodClosure {tree with params := emptyMethodParams} name home
      false none) h₁ (.ok ⟨.inl k,fn⟩))
    (named : Runs δ h₁ (setFunctionName fn (.inl k) (some (lit "get"))) h₂ (.ok ()))
    (defined : Executes δ h₂ (.invoke home (.defineOwn k
      ⟨.accessor (some (some fn)) none,some enumerable,some true⟩)) h₃ (.ok true)) :
    Runs δ h (methodDefinitionEvaluation tree name .getter home enumerable) h₃ (.ok none) := by
  apply Runs.bind_normal made
  apply Runs.bind_normal named
  exact .step defined .done

theorem setter_keeps_parameter
    (made : Runs δ h (createMethodClosure tree name home false none) h₁ (.ok ⟨.inl k,fn⟩))
    (named : Runs δ h₁ (setFunctionName fn (.inl k) (some (lit "set"))) h₂ (.ok ()))
    (defined : Executes δ h₂ (.invoke home (.defineOwn k
      ⟨.accessor none (some (some fn)),some enumerable,some true⟩)) h₃ (.ok true)) :
    Runs δ h (methodDefinitionEvaluation tree name .setter home enumerable) h₃ (.ok none) := by
  apply Runs.bind_normal made
  apply Runs.bind_normal named
  exact .step defined .done

theorem setter_after_getter (getter setter : ObjectId) (extensible : Bool) :
    Descriptor.validate extensible (accessorMethodDescriptor setter true enumerable)
      (some (accessorMethodDescriptor getter false enumerable).complete) =
        some ⟨.accessor (some getter) (some setter),enumerable,true⟩ := rfl

theorem getter_after_setter (getter setter : ObjectId) (extensible : Bool) :
    Descriptor.validate extensible (accessorMethodDescriptor getter false enumerable)
      (some (accessorMethodDescriptor setter true enumerable).complete) =
        some ⟨.accessor (some getter) (some setter),enumerable,true⟩ := rfl

theorem setter_length (ts : Stream) (params : Env) (children : List Node) :
    let formal := Node.production .FormalParameter ts params children
    expectedArgumentCount (.production .PropertySetParameterList ts params [formal]) =
      if formalHasInitializer formal then 0 else 1 := by
  intro formal
  change (List.takeWhile (fun n : Node => n.symbol == some .FormalParameter &&
    !formalHasInitializer n) [formal]).length = _
  cases h : formalHasInitializer formal <;> simp [List.takeWhile,h,
    show formal.symbol = some .FormalParameter from rfl]

theorem async_definition_failure
    (made : Runs δ h (createMethodClosure tree name home true none) h₁ (.ok ⟨.inl k,fn⟩))
    (named : Runs δ h₁ (setFunctionName fn (.inl k)) h₂ (.ok ()))
    (refused : Executes δ h₂ (.invoke home (.defineOwn k
      ⟨.data (some (.object fn)) (some true),some enumerable,some true⟩)) h₃ (.ok false)) :
    Runs δ h (methodDefinitionEvaluation tree name .asynchronous home enumerable)
      h₃ (.error (.fault .typeError)) := by
  apply Runs.bind_normal made
  apply Runs.bind_normal named
  exact .step refused .done

end Checks.Methods
