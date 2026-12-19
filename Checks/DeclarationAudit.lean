import Ecma262.Runtime.DeclarationAudit

namespace Checks.DeclarationAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.DeclarationAudit
open Grammar ScriptSyntax ReferenceRecords EnvironmentRecords

variable {δ : Dispatch} {r : Realm} {strict : Bool} {h final : Heap} {ctx : ExecutionContext}
  {env : EnvId} {c : Container} {d : Declarative} {n : JSString} {obj : ObjectId}
  {error : Abrupt}

private def bare (n : JSString) : BindingList := [([n],.identifier n none)]

theorem required_initializers :
    accepted .mutable (bare (lit "x")) = true ∧
    accepted .constant (bare (lit "x")) = false ∧
    accepted .resource (bare (lit "x")) = false ∧
    accepted .asyncResource (bare (lit "x")) = false := by decide

theorem prohibited (k : Declarations.Kind) :
    accepted k (bare (lit "let")) = false ∧ accepted k (bare n ++ bare n) = false := by
  constructor <;> rw [Bool.eq_false_iff,ne_eq,accepted_iff] <;> simp [bare,names]

/-- No second assignment to undefined when a var declaration repeats. -/
theorem repeated_var (n : JSString) :
    Runs δ h (variableStatement r strict ((bindingItems (bare n ++ bare n)).map (·.denote r))) final out ↔
      final = h ∧ out = .ok (.normal none) := EnvironmentRecords.finish_iff

theorem head_linebreak {a u : Token} (breakLine : u.lineBefore = true) :
    ¬Nonempty (Parse cfg .AwaitUsingDeclarationHead [] [a,u]) := by
  rintro ⟨parse⟩
  obtain ⟨_,_,span,_,_,line,_⟩ := await_head parse
  cases span
  simp [sameLine,breakLine] at line

private def literal (v : Value) : AssignmentRhs := .expression (.done (.value v))

private theorem literal_initial (v : Value) : initial δ r n (literal v) = success v := by
  simp only [literal,initial,evaluateValue,valueOf,run_done,followed_success,ReferenceRecords.get]

/-- An await-using null value schedules an await on later disposal even
though it has no dispose method. The binding is initialized to null. -/
theorem async_null (head : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (free : c.unlinked n)
    (waiting : d.bindings n = some ⟨.immutableBinding true,none⟩) :
    Runs δ h (lexicalStep r strict (mode r .asyncResource)
      (.identifier n (some (literal .null)))) final out ↔
      final = store h env (c.embed
        ({d with resources := d.resources ++ [marker]}.put n
          (some ⟨.immutableBinding true,some .null⟩))) ∧ out = .ok () := by
  have present : d.hasBinding n := by simp [Declarative.hasBinding,waiting]
  rw [local_step head scope record present,literal_initial,followed_success]
  simp only [mode,finishBinding,acquire,DisposeKind.isAsync,followed_success]
  exact push_initialize record free waiting marker

theorem sync_null (head : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (free : c.unlinked n)
    (waiting : d.bindings n = some ⟨.immutableBinding true,none⟩) :
    Runs δ h (lexicalStep r strict (mode r .resource)
      (.identifier n (some (literal .null)))) final out ↔
      final = store h env (c.embed (d.put n (some ⟨.immutableBinding true,some .null⟩))) ∧
        out = .ok () := by
  have present : d.hasBinding n := by simp [Declarative.hasBinding,waiting]
  rw [local_step head scope record present,literal_initial,followed_success]
  simp only [mode,finishBinding,acquire,DisposeKind.isAsync,followed_success,push,Bool.false_eq_true,ite_false]
  exact Container.initialize_iff record free waiting

/-- A throwing async getter is final. It does not select the synchronous
fallback or initialize the current binding or any later ones. -/
theorem getter_throws (rest : List BindingItem)
    (head : h.contexts.head? = some ctx) (scope : ctx.lexical = some env)
    (record : h.envs env = some (c.embed d)) (present : d.hasBinding n)
    (lookup : Executes δ h (.invoke obj (.get (.sym r.asyncDisposeSymbol) (.object obj)))
      final (.error error)) :
    Runs δ h (lexicalDeclaration r strict (mode r .asyncResource)
      (.identifier n (some (literal (.object obj))) :: rest)) final (.error error) := by
  rw [lexical_cons]
  apply Runs.bind_abrupt
  apply acquisition_failure head scope record present
    (v := .object obj) (mid := h) (by rw [literal_initial]; exact ⟨rfl,rfl⟩)
  rw [← run_acquire]
  exact .step lookup .done

theorem async_fallback {mid : Heap} {fn : ObjectId} {cell : Cell}
    (first : Executes δ h (.invoke obj (.get (.sym r.asyncDisposeSymbol) (.object obj)))
      mid (.ok .undefined))
    (second : Executes δ mid (.invoke obj (.get (.sym r.disposeSymbol) (.object obj)))
      final (.ok (.object fn)))
    (record : final.objects fn = some {cell with callable := true})
    (wrap : Runs δ final (wrapDisposeMethod r fn) after (.ok wrapped)) :
    Runs δ h (getDisposeMethod r (.object obj) (.asyncDispose (wrapDisposeMethod r))) after
      (.ok (some wrapped)) :=
  .step first (.step second (.step (.read record) (wrap.bind_normal .done)))

theorem anonymous_rhs (x : Syntax.Expr) (make : (Key ⊕ PrivateName) → Program Value)
    (anon : x.named r = some make) :
    initial δ r n (x.rhs r) = run δ (make (.inl (.str n))) := by
  rw [IR.Expr.rhs_eq,anon]
  rfl

end Checks.DeclarationAudit
