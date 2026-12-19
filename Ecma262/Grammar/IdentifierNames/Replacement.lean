module

public import Ecma262.Grammar.IdentifierNames.Errors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierNames
open LexicalAudit

variable {c : Config} {n : Node} {ps : Source}

/-- An unescaped IdentifierName ending just before the given suffix.
The witness keeps its right-hand side so it can be used as the left
operand of the recursive rule. -/
private def Plain (c : Config) (ps rest : Source) : Prop :=
  ∃ rhs : List Atom, Rule.mk [] rhs .always ∈ productions c .IdentifierName ∧
    ∃ body : Derivation c (productions c) (fun _ => false) rhs
      (input ps ++ input rest) (input rest),
    Decodes c (.production .IdentifierName (input ps) (fun _ => false) body.forest) ps

private theorem unescaped (ok : Allowed ps) (cfg : Config) (rest : Source) : Plain cfg ps rest := by
  obtain ⟨p,xs,rfl⟩ : ∃ p xs, ps = p :: List.reverse xs := by
    cases ps with
    | nil => exact False.elim ok
    | cons p xs => exact ⟨p,xs.reverse,by simp⟩
  induction xs generalizing rest with
  | nil =>
    obtain ⟨start⟩ := allowed_char cfg rest (start := true) (p := p) ok.1
    refine ⟨_,.head _,.call (part := input [p]) (ts := input rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) start rfl .done,?_⟩
    exact .first (.direct (allowed_char cfg [] ok.1))
  | cons q xs ih =>
    have eq : p :: (q :: xs).reverse = (p :: xs.reverse) ++ [q] := by simp
    rw [eq] at ok ⊢
    obtain ⟨base,last⟩ := (allowed_append (List.cons_ne_nil _ _)).mp ok
    obtain ⟨rhs,row,body,head⟩ := ih (q :: rest) base
    obtain ⟨part⟩ := allowed_char cfg rest last
    refine ⟨_,.tail _ (.head _),?_⟩
    rw [show input ((p :: xs.reverse) ++ [q]) = input (p :: xs.reverse) ++ input [q] from List.map_append,
      List.append_assoc]
    refine ⟨.call (part := input (p :: xs.reverse)) (ts := input (q :: rest)) row (by simp) body rfl
      (.call (part := input [q]) (ts := input rest) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) part rfl .done),?_⟩
    exact .more head (.direct (allowed_char cfg [] last))

private theorem cast_root {ts ts' : Stream} (d : Parse c .IdentifierName [] ts)
    (eq : ts = ts') : root (eq ▸ d : Parse c .IdentifierName [] ts') = root d := by
  cases eq
  rfl

/-- Replacing every accepted escape by its contributed source character
produces a derivation with exactly the same decoded sequence. There is
no restriction on the number of characters or the UTF-16 length. -/
theorem Allowed.replacement (ok : Allowed ps) (cfg : Config) :
    ∃ d : Parse cfg .IdentifierName [] (input ps), identifierCodePoints (root d) = some ps := by
  obtain ⟨rhs,row,body,decoded⟩ := unescaped ok cfg []
  let d : Parse cfg .IdentifierName [] (input ps ++ []) :=
    .call (part := input ps) (ts := []) row (by simp) body rfl .done
  refine ⟨List.append_nil (input ps) ▸ d,?_⟩
  rw [cast_root]
  change identifierCodePoints (.production .IdentifierName (input ps ++ [])
    (fun _ => false) body.forest) = some ps
  rw [List.append_nil]
  exact (decoded.result ps).mpr ⟨rfl,ok⟩

theorem replace_escapes (d : Parse c .IdentifierName [] (input xs))
    (ok : identifierCodePoints (root d) = some ps) (cfg : Config) :
    ∃ d' : Parse cfg .IdentifierName [] (input ps), identifierCodePoints (root d') = some ps := by
  exact ((name_iff d _).mp ok).2.replacement cfg

end Ecma262.Grammar.IdentifierNames
