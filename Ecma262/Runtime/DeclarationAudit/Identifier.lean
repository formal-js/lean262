module

public import Ecma262.Runtime.DeclarationAudit.Entries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DeclarationAudit
open Grammar ScriptSyntax

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
  {ts : Stream} {ρ : Env} {children : List Node} {name : JSString}

theorem id_same
    (spans : children.flatMap Node.span = ts)
    (bound : boundNames (.production .BindingIdentifier ts ρ children) = .ok [name]) :
    identifierStringValue (.production .BindingIdentifier ts ρ children) = some name := by
  conv at bound => lhs; whnf
  split at bound <;> try contradiction
  · rename_i span env token eq
    rw [eq]
    let forward (x : Option (List CodePoint)) : Option (List CodePoint) := do
      return (← [x].mapM id).flatten
    have single (x : Option (List CodePoint)) : forward x = x := by
      cases x <;> simp [forward,List.mapM_cons,List.mapM_nil]
    change (show Option JSString from do
      fromUnits ((← forward (forward (identifierCodePoints token))).flatMap UTF16.encode)) = _
    rw [single,single]
    unfold ModuleNames.identifier at bound
    split at bound <;> try contradiction
    split at bound <;> try contradiction
    rename_i pts h
    rw [h]
    split at bound <;> try contradiction
    split at bound <;> try contradiction
    rename_i s value
    cases bound
    exact value
  · rename_i terminal eq
    cases eq
    simp only [List.flatMap_cons,List.flatMap_nil,Node.span,List.append_nil] at spans
    subst ts
    change (show Option JSString from do
      fromUnits ((← (Node.terminal terminal).text.mapM asPoint).flatMap UTF16.encode)) = _
    split at bound <;> try contradiction
    all_goals
      rename_i word
      rw [word]
      cases bound
      rfl

private theorem valid_inner {cfg : Config}
    (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal
      (.production .BindingIdentifier ts ρ children) = true) :
    validIdentifier cfg.strict cfg.moduleGoal (.production .BindingIdentifier ts ρ children) = true := by
  cases strict : cfg.strict <;> cases goal : cfg.moduleGoal <;>
    rw [strict,goal] at valid <;> try exact valid
  simp only [validIdentifier] at valid ⊢
  cases decoded : identifierCodePoints (.production .BindingIdentifier ts ρ children) <;>
    rw [decoded] at valid <;> try contradiction
  simp only [Bool.false_or,Bool.true_or,Bool.false_and,Bool.true_and,
    Bool.and_true,Bool.false_eq_true,ite_false,Id.run,pure] at valid ⊢
  repeat (split at valid <;> try contradiction)
  simp_all

/-- The bound name and the compiler's StringValue coincide even for
escaped spellings. The span condition is supplied by the derivation
and matters for the terminal alternatives yield and await. -/
theorem declaration_identifier {c : Config} {rest : Stream} {body : List Atom}
    (d : Derivation c (productions c) ρ body (ts ++ rest) rest)
    (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal
      (.production .BindingIdentifier ts ρ d.forest) = true)
    (bound : boundNames (.production .BindingIdentifier ts ρ d.forest) = .ok [name]) :
    compile r opts cfg path (.production .BindingIdentifier ts ρ d.forest) = .ok (.name name) :=
  compile_id valid (valid_inner valid) (id_same (List.append_cancel_right d.forest_span) bound)

end Ecma262.Runtime.DeclarationAudit
