import Ecma262.Runtime.OptionalAudit

namespace Checks.OptionalAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.ReferenceRecords Ecma262.Runtime.OptionalAudit

variable {r : Realm} {δ : Dispatch} {h after final : Heap} {name : JSString}
    {strict tail : Bool} {args : Arguments} {o : ObjectId}

/-- A skipped optional chain performs no key evaluation or argument
evaluation, including a read of an unavailable IdentifierName. -/
theorem null_base (key : Evaluation) :
    Runs δ h (optionalChain r (.done (.value .null)) (.computed key strict)
      [.call args tail,.unavailableName strict]) final out ↔
      final = h ∧ out = .ok (.value .undefined) :=
  skip _ _ (.inr rfl)

/-- Falsy primitives and objects with [[IsHTMLDDA]] both produce an
ordinary reference. A computed object key is still raw here. -/
theorem uncoerced (k : ObjectId) (web : r.options.web.enabled = true)
    (dda : r.options.web.hasIsHTMLDDA o = true) :
    (Value.object o).toBoolean r.options.web = false ∧
    ∀ v ∈ [Value.boolean false,.object o],
      run δ (optionalChain r (.done (.value v)) (.computed (.done (.value (.object k))) strict) []) =
        success (property v (.object k) none strict) := by
  refine ⟨by simp [Value.toBoolean,web,dda],?_⟩
  intro v mem
  have defined : v ≠ .undefined := by rintro rfl; simp at mem
  have nonnull : v ≠ .null := by rintro rfl; simp at mem
  rw [proceed _ _ defined nonnull]
  simp only [chain,List.foldl_nil,step,evaluateValue,run_done,valueOf,ReferenceRecords.get,
    followed_success]

theorem super_receiver (actual raw : Value) :
    run δ (optionalChain r (.done (property (.object o) raw (some actual) strict))
        (.call args tail) []) =
      followed (valueOf δ r (property (.object o) raw (some actual) strict)) fun fn =>
        if fn = .undefined ∨ fn = .null then success (.value .undefined)
        else invocation δ fn actual args tail := optional_call

/-- The same getter result triggers argument evaluation in `obj?.m()`
but suppresses it in `obj?.m?.()`. Compare the final heaps as well. -/
theorem getter_null
    (getter : method δ o (.get (.str name) (.object o)) h after (.ok .null))
    (abruptArgs : Runs δ after args final (.error err)) :
    let head := ChainStep.named name strict
    let suffix := ChainStep.call args tail
    let base := Program.done (Operand.value (.object o))
    Runs δ h (optionalChain r base head [suffix]) final (.error err) ∧
      Runs δ h (optionalChain r (optionalChain r base head []) suffix [])
        after (.ok (.value .undefined)) := by
  have read : Runs δ h (getValue r (property (.object o) (.string name) none strict))
      after (.ok .null) :=
    value_ok.mpr ⟨_,get_ok.mpr ⟨h,o,h,.str name,⟨rfl,rfl⟩,⟨rfl,rfl⟩,getter,rfl⟩⟩
  constructor
  · change run δ _ _ _ _
    rw [continued_call name (by simp) (by simp),← run_value,followed_error]
    exact .inr ⟨_,_,read,(rejected (by simp)).mpr (.inr ⟨_,abruptArgs,rfl⟩)⟩
  · change run δ _ _ _ _
    rw [another_guard name (by simp) (by simp),optional_call,← run_value,followed_ok]
    exact ⟨_,_,read,rfl,rfl⟩

theorem private_strict (entry : h.contexts.head? = some ctx)
    (present : ctx.privateEnv = some env)
    (lookup : EnvironmentRecords.PrivateLookup name env p) :
    Runs δ h (optionalChain r (.done (.value (.object o))) (.privateName name) [])
      h (.ok (privateRef (.object o) p none true)) := by
  change run δ _ _ _ _
  rw [proceed _ _ (by simp) (by simp)]
  exact ⟨ctx,env,p,entry,present,lookup,rfl,rfl⟩

theorem expression_error (path : List Nat) (opts : ScriptSyntax.Options) (cfg : Grammar.Config)
    (lead : Grammar.Node) (ts : Grammar.Stream) (ρ : Grammar.Env) :
    (Grammar.Node.production .OptionalChain ts ρ
      [lead,.production .TemplateLiteral ts ρ []]).fold (ScriptSyntax.compileNode r opts)
        path cfg tail = .error .syntaxError := template ..

theorem annexB_invalid (base suffix op : Grammar.Node) (ts : Grammar.Stream) (ρ : Grammar.Env) :
    Grammar.ExpressionErrors.validAssignment false true (lhs ts ρ base suffix) op = false :=
  assignment ..

theorem decimal_forbidden (cfg : Grammar.Config) (xs : Grammar.Source) :
    ¬ Grammar.lexical cfg .OptionalChainingPunctuator (63 :: 46 :: 48 :: xs) (48 :: xs) :=
  fun h => (by decide : ¬ ((48 : CodePoint).val < 48 ∨ 57 < (48 : CodePoint).val))
    ((punctuator 48 xs).mp h)

end Checks.OptionalAudit
