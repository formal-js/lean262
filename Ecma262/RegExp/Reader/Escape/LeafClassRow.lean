module

public import Ecma262.RegExp.Reader.Escape.LeafSets

@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts rest : Grammar.Stream} {xs : List Node}

theorem sets_result
    (tag : nt = .ClassContents ∨ nt = .ClassSetExpression ∨ nt = .ClassUnion ∨
       nt = .ClassIntersection ∨ nt = .ClassSubtraction ∨ nt = .ClassSetOperand ∨
       nt = .NestedClass ∨ nt = .ClassStringDisjunction)
    (mem : r ∈ productions {} nt) (cs : Parts k r.rhs xs) :
    Total k (.production nt ts ρ xs) := by
  rcases tag with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    first
    | change _ ∈ rulesClassContents at mem
    | change _ ∈ rulesClassSetExpression at mem
    | change _ ∈ rulesClassUnion at mem
    | change _ ∈ rulesClassIntersection at mem
    | change _ ∈ rulesClassSubtraction at mem
    | change _ ∈ rulesClassSetOperand at mem
    | change _ ∈ rulesNestedClass at mem
    | change _ ∈ rulesClassStringDisjunction at mem
  all_goals
    simp only [rulesClassContents,rulesClassSetExpression,rulesClassUnion,rulesClassIntersection,
      rulesClassSubtraction,rulesClassSetOperand,rulesNestedClass,rulesClassStringDisjunction,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    repeat' (first | (rcases mem with rfl | mem) | cases mem)
  all_goals
    cases cs <;> repeat' (rename_i tail; change Parts _ _ _ at tail; cases tail)
  all_goals
    try simp only [Result] at *
    intro ic
    unfold compileToCharSet compileToCharSetWith
    rw [folded]
    dsimp only [Node.symbol,Node.children,List.map_cons,List.map_nil,Option.bind_eq_bind]
  all_goals
    repeat' first
    | rfl
    | (rename_i h; exact h ic)
    | (rename_i h _; exact h ic)
    | (rename_i h _ _; exact h ic)
    | (rename_i h _ _ _; exact h ic)
    | (rename_i h _ _ _ _; exact h ic)
    | (rename_i h _ _ _ _ _; exact h ic)
    | (rename_i h;exact h.2 ic)
    | apply Leaf.bind
    | intro
  all_goals
    rename_i opening part e cs h _
    let a := compileToCharSet (mode k) ic (.production .ClassContents part e cs) k.annex
    change (if spelling opening = [91,94] then a.bind (fun s => some (characterComplement ic s))
            else a).isSome = true
    split
    · exact Leaf.bind (h ic) (fun _ => rfl)
    exact h ic

theorem bracket_result (mem : r ∈ productions {} .CharacterClass)
    (cs : Parts k r.rhs xs) : Result k .CharacterClass (.production .CharacterClass ts ρ xs) := by
  change _ ∈ rulesCharacterClass at mem
  simp only [rulesCharacterClass,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  all_goals cases cs <;> repeat' (rename_i tail; change Parts _ _ _ at tail; cases tail)
  all_goals
    rename_i h _
    intro ic
    unfold compileCharacterClass compileCharacterClassWith
    dsimp only [Option.bind_eq_bind]
    exact Leaf.bind (h ic) (fun _ => rfl)

end Ecma262.RegExp.Reader.Leaf
