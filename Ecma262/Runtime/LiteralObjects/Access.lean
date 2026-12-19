module

public import Ecma262.Runtime.LiteralObjects.Identifiers
public import Ecma262.Runtime.Conventions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LiteralObjects.Names
open Grammar

variable {δ : Dispatch} {h h' : Heap} {out : Outcome Operand} {u : Units}

/-- The translated expression is still a simple assignment target.
No artificial read of the result or write of a property has occurred. -/
def member (x : Syntax.Expr) (strict : Bool) : Syntax.Expr :=
  {code := .unavailableKey x.code strict, target := .simple}

def superMember (strict : Bool) : Syntax.Expr :=
  {code := .superUnavailableKey strict, target := .simple}

theorem member_translation (r : Realm) (c : Config) (legacy tail : Bool)
    (x : Syntax.Expr) (large : 2^53 ≤ u.length) :
    Syntax.production r c legacy .MemberExpression
      [.expression x,.word [46],.oversizedName u large] tail =
      .ok (.expression (member x c.strict)) ∧
    Syntax.production r c legacy .CallExpression
      [.expression x,.word [46],.oversizedName u large] tail =
      .ok (.expression (member x c.strict)) := ⟨rfl,rfl⟩

theorem super_translation (r : Realm) (c : Config) (legacy tail : Bool)
    (large : 2^53 ≤ u.length) :
    Syntax.production r c legacy .SuperProperty
      [.word [115,117,112,101,114],.word [46],.oversizedName u large] tail =
      .ok (.expression (superMember c.strict)) := rfl

theorem chain_translation (r : Realm) (c : Config) (legacy tail : Bool)
    (large : 2^53 ≤ u.length) (first : IR.Step) (rest : List IR.Step) (priv : Bool) :
    Syntax.production r c legacy .OptionalChain [.word [63,46],.oversizedName u large] tail =
      .ok (.chain (.unavailableName c.strict) [] false) ∧
    Syntax.production r c legacy .OptionalChain
      [.chain first rest priv,.word [46],.oversizedName u large] tail =
      .ok (.chain first (rest ++ [.unavailableName c.strict]) false) :=
  ⟨rfl,rfl⟩

/-- This characterization retains exactly the final heap and abrupt
outcome of all effects of evaluating and reading the base. -/
theorem member_iff (r : Realm) (x : Syntax.Expr) (strict : Bool) :
    Runs δ h ((member x strict).eval r) h' out ↔
      ∃ e, Runs δ h (evalValue r (x.eval r)) h' (.error e) ∧ out = .error e := by
  unfold member
  simp only [IR.Expr.eval,IR.Code.denote,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl]
  rw [Program.bind_assoc,Conventions.question_iff]
  exact ⟨fun a => a.resolve_left fun ⟨_,_,_,rest⟩ => no_missing rest,.inr⟩

theorem super_iff (r : Realm) (strict : Bool) :
    Runs δ h ((superMember strict).eval r) h' out ↔
      ∃ e, Runs δ h resolveThisBinding h' (.error e) ∧ out = .error e := by
  unfold superMember
  simp only [IR.Expr.eval,IR.Code.denote,show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl]
  rw [Program.bind_assoc,Conventions.question_iff]
  exact ⟨fun a => a.resolve_left fun ⟨_,_,_,rest⟩ => no_missing rest,.inr⟩

def readBase (r : Realm) (base : Evaluation) : Program (Value × Operand) := do
  readOperand r (← base)

private theorem no_tail (r : Realm) (rest : List ChainStep)
    (k : Outcome JSString → Evaluation) :
    ¬ Runs δ h (rest.foldl (extendChain r) (.step (.resolve none) k)) h' out := by
  induction rest generalizing k with
  | nil => exact no_missing
  | cons _ _ ih => exact ih _

theorem extended_iff (r : Realm) (base : Evaluation) (strict : Bool) :
    Runs δ h (extendChain r base (.unavailableName strict)) h' out ↔
      ∃ e, Runs δ h (readBase r base) h' (.error e) ∧ out = .error e := by
  have eq : extendChain r base (.unavailableName strict) =
      Program.bind (readBase r base) (fun p =>
        chainEvaluation r p.1 p.2 (.unavailableName strict)) := by
    unfold readBase
    rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    rfl
  rw [eq,Conventions.question_iff]
  exact ⟨fun a => a.resolve_left fun ⟨_,_,_,rest⟩ => no_missing rest,.inr⟩

/-- Nullish values skip the *whole* optional chain, even with further
arguments, calls or property keys. All other bases must supply SV. -/
theorem optional_iff (r : Realm) (base : Evaluation) (strict : Bool) (rest : List ChainStep) :
    Runs δ h (optionalChain r base (.unavailableName strict) rest) h' out ↔
      (∃ v ref, Runs δ h (readBase r base) h' (.ok (v,ref)) ∧
        (v = .undefined ∨ v = .null) ∧ out = .ok (.value .undefined)) ∨
      (∃ e, Runs δ h (readBase r base) h' (.error e) ∧ out = .error e) := by
  have eq : optionalChain r base (.unavailableName strict) rest =
      Program.bind (readBase r base) (fun p =>
        if p.1 = .undefined ∨ p.1 = .null then .done (.value .undefined)
        else rest.foldl (extendChain r) (chainEvaluation r p.1 p.2 (.unavailableName strict))) := by
    unfold readBase
    rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
    rfl
  rw [eq,Conventions.question_iff]
  apply or_congr_left
  constructor
  · rintro ⟨mid,⟨v,ref⟩,read,tail⟩
    split at tail
    · rename_i nullish
      cases tail
      exact ⟨v,ref,read,nullish,rfl⟩
    · exact False.elim (no_tail r rest _ tail)
  · rintro ⟨v,ref,read,nullish,rfl⟩
    refine ⟨_,_,read,?_⟩
    rw [ite_eq_left nullish]
    exact .done

end Ecma262.Runtime.LiteralObjects.Names
