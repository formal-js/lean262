module

public import Ecma262.Grammar.IdentifierNames.Errors
public import Ecma262.Grammar.Declarations.Bindings

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.BindingPatterns
open Grammar

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Config} {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}

/-- Keep the actual lexical derivation of a binding identifier. An
identifierName token always starts with an IdentifierStart, even when
the first code point was represented by a Unicode escape. -/
inductive Spelling (c : Config) : List Node → Prop where
  | name {t : Token} {us : Grammar.Stream} {σ : Env}
      (d : Parse c .IdentifierName [] (input t.text)) :
      Spelling c [.production .Identifier us σ [.token .IdentifierName t [root d]]]
  | yieldWord {w : Grammar.Stream} (word : spelling w = [121,105,101,108,100]) :
      Spelling c [.terminal w]
  | awaitWord {w : Grammar.Stream} (word : spelling w = [97,119,97,105,116]) :
      Spelling c [.terminal w]

theorem lexical {stream : Grammar.Stream}
    (d : Derivation c (productions c) ρ [.call .IdentifierName []] stream []) :
    ∃ q : Parse c .IdentifierName [] stream, d.forest = [root q] := by
  cases d with
  | call found enabled sub check last =>
    cases last
    refine ⟨.call found enabled sub check .done,?_⟩
    simp only [Derivation.forest,root,List.append_nil]
    rfl

private def layer (v : Option Source) : Option Source := do
  return (← [v].mapM id).flatten

private theorem one (v : Option Source) : layer v = v := by
  cases v <;> simp [layer]

private theorem token {t : Token} {name : JSString}
    (d : Parse c .IdentifierName [] (input t.text))
    (decoded : identifierStringValue (.production .BindingIdentifier ts ρ
      [.production .Identifier us σ [.token .IdentifierName t [root d]]]) = some name) :
    ModuleNames.identifier (.token .IdentifierName t [root d]) = .ok name := by
  change (do return ← fromUnits ((← layer (layer (identifierCodePoints
    (.token .IdentifierName t [root d])))).flatMap UTF16.encode) : Option JSString) = _ at decoded
  rw [one,one,IdentifierNames.token_points] at decoded
  cases read : identifierCodePoints (root d) with
  | none => rw [read] at decoded; contradiction
  | some ps =>
    obtain ⟨dec,_⟩ := (IdentifierNames.name_iff d ps).mp read
    have nonempty := dec.nonempty
    rw [read] at decoded
    have unit : fromUnits (ps.flatMap UTF16.encode) = some name := by
      change (do return ← fromUnits (ps.flatMap UTF16.encode) : Option JSString) = _ at decoded
      simpa using decoded
    have shape : ∃ v τ x xs, root d = .production .IdentifierName v τ (x::xs) := by
      generalize root d = n at dec ⊢
      cases dec <;> exact ⟨_,_,_,_,rfl⟩
    obtain ⟨_,_,_,_,eq⟩ := shape
    have tok := (IdentifierNames.token_points t (root d)).trans read
    rw [eq] at tok ⊢
    unfold ModuleNames.identifier
    simp only [tok]
    cases ps with
    | nil => contradiction
    | cons =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,unit]
      rfl

theorem Spelling.bound {name : JSString} (h : Spelling c xs)
    (decoded : identifierStringValue (.production .BindingIdentifier ts ρ xs) = some name) :
    ∃ ns, boundNames (.production .BindingIdentifier ts ρ xs) = .ok ns := by
  change ∃ ns, Declarations.identifierNames _ = .ok ns
  cases h with
  | name d =>
    have tok := token d decoded
    change ∃ ns, (do return [← ModuleNames.identifier _] : ModuleResult (List JSString)) = .ok ns
    rw [tok]
    exact ⟨_,rfl⟩
  | yieldWord w | awaitWord w =>
    change (Node.terminal _).text = _ at w
    unfold Declarations.identifierNames
    simp only [w]
    exact ⟨_,rfl⟩

end Ecma262.Runtime.StatementAudit.BindingPatterns
