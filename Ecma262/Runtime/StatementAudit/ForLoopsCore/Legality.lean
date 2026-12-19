module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Sites

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}


open Declarations
open ExpressionCoverage.Script (Supply)

open StatementErrors

private def special : Option Slot → Bool
  | some (.call .ForDeclaration) | some (.call .Initializer) | none => true
  | _ => false

private theorem specialHit (sym : x.symbol = some .ForDeclaration ∨ x.symbol = some .Initializer) :
    special (position x) = true := by
  cases x <;> simp only [Node.symbol,Option.some.injEq] at sym <;>
    rcases sym with h|h <;> cases h <;> rfl

private theorem unique {a b : Node} (short : (xs.filter (special ∘ position)).length ≤ 1)
    (ha : a ∈ xs) (sa : special (position a) = true)
    (hb : b ∈ xs) (sb : special (position b) = true) : a = b := by
  have aa : a ∈ xs.filter (special ∘ position) := List.mem_filter.mpr ⟨ha,sa⟩
  have bb : b ∈ xs.filter (special ∘ position) := List.mem_filter.mpr ⟨hb,sb⟩
  generalize xs.filter (special ∘ position) = zs at aa bb short
  match zs with
  | [] => contradiction
  | [_] => exact (List.mem_singleton.mp aa).trans (List.mem_singleton.mp bb).symm
  | _::_::_ => simp at short

/-- The Annex B initializer and normal lexical iteration headers are
mutually exclusive, and there is at most one lexical iteration header. -/
theorem legalNames (origin : Origin c (.production k ts ρ xs))
    (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (ok : Checked r opts cfg (.production k ts ρ xs))
    (mem : x ∈ xs) (sym : x.symbol = some .ForDeclaration)
    (bound : boundNames x = .ok names) : validLexicalNames names = true := by
  have hit := specialHit (Or.inl sym)
  have m := row origin kind
  rcases kind with rfl|rfl
  · have table : ((rows c .ForStatement).map (List.map project)).all
        (fun ps => ps.all (fun p => !special p)) = true := by rfl
    have no := List.all_eq_true.mp (List.all_eq_true.mp table _ m) _
      (List.mem_map_of_mem (f := position) mem)
    simp [hit] at no
  have table : ((rows c .ForInOfStatement).map (List.map project)).all
      (fun ps => decide ((ps.filter special).length ≤ 1)) = true := by
    cases c with
    | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl
  have short := of_decide_eq_true (List.all_eq_true.mp table _ m)
  rw [List.filter_map,List.length_map] at short
  let loop := Node.production .ForInOfStatement ts ρ xs
  have no : direct loop .Initializer = none := by
    cases e : xs.find? (·.symbol == some .Initializer) with
    | none => exact e
    | some z =>
      have sy : z.symbol = some .Initializer := by have zsym := List.find?_some e; exact eq_of_beq zsym
      have same := unique short mem hit (List.mem_of_find?_eq_some e) (specialHit (.inr sy))
      rw [← same,sym] at sy
      contradiction
  have yes : direct loop .ForDeclaration = some x := by
    cases e : xs.find? (·.symbol == some .ForDeclaration) with
    | none =>
      have some : (xs.find? (·.symbol == some .ForDeclaration)).isSome := by
        rw [List.find?_isSome]
        exact ⟨x,mem,by simp [sym]⟩
      rw [e] at some
      contradiction
    | some z =>
      have sy : z.symbol = some .ForDeclaration := by have zsym := List.find?_some e; exact eq_of_beq zsym
      have same := unique short mem hit (List.mem_of_find?_eq_some e) (specialHit (.inl sy))
      rw [same];exact e
  have valid := ok.valid
  unfold loop at *
  simp only [accepted,validStatementNode,Node.symbol,checkIteration,no,
    Option.isSome_none,Bool.false_eq_true,ite_false,yes] at valid
  cases stmt : direct (.production .ForInOfStatement ts ρ xs) .Statement with
  | none => rw [stmt] at valid; contradiction
  | some body =>
    simp only [stmt] at valid
    cases labelled : isLabelledFunction body <;> rw [labelled] at valid <;> try contradiction
    rw [bound] at valid
    cases test : validLexicalNames names
    · simp only [Bind.bind,Except.bind,test,Bool.false_eq_true,ite_false] at valid
      contradiction
    · rfl

end Ecma262.Runtime.StatementAudit.ForLoops
