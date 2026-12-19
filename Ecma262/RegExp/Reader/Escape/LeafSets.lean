module

public import Ecma262.RegExp.Reader.Escape.LeafInterval

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node}
    {n : Nat} {ts : Grammar.Stream} {xs : List Node}

theorem set_character (mem : r ∈ productions {} .ClassSetCharacter)
    (cs : Parts k r.rhs xs)
    (no : isCharacterClass (.production .ClassSetCharacter ts ρ xs) = false) :
    Result k .ClassSetCharacter (.production .ClassSetCharacter ts ρ xs) := by
  have yes : Decoded (.production .ClassSetCharacter ts ρ xs) := by
    change _ ∈ rulesClassSetCharacter at mem
    simp only [rulesClassSetCharacter,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    all_goals
      cases cs <;> rename_i tail <;> cases tail
      all_goals first | exact ⟨8,rfl⟩ | (rename_i h last; cases last;exact h.1)
  exact ⟨⟨yes,no⟩,fun _ => compile_point yes⟩

theorem set_interval (mem : r ∈ productions {} .ClassSetRange)
    (cs : Parts k r.rhs xs)
    (ok : validPatternNode k.annex k.sets root n (.production .ClassSetRange ts ρ xs) = true) :
    Total k (.production .ClassSetRange ts ρ xs) := by
  change _ ∈ rulesClassSetRange at mem
  cases List.mem_singleton.mp mem
  cases cs with
  | @call _ _ pa ea ca _ _ a tail =>
    cases tail with
    | chars next =>
      cases next with
      | @call _ _ pb eb cb _ _ b last =>
        cases last
        intro ic
        let x := Node.production .ClassSetCharacter pa ea ca
        let y := Node.production .ClassSetCharacter pb eb cb
        change ((compileToCharSet (mode k) ic x k.annex).bind fun left =>
          (compileToCharSet (mode k) ic y k.annex).bind fun right =>
          (compileRange (mode k) false x y left right).bind fun range =>
          some (maybeSimpleCaseFolding ic range)).isSome = true
        exact Leaf.bind (a.2 ic) fun _ => Leaf.bind (b.2 ic) fun _ =>
          Leaf.bind (interval a.1 b.1 ok false _ _) fun _ => rfl

private theorem character_string {ps : Grammar.Stream} {e : Env} {cs : List Node}
    (a : Result k .ClassSetCharacter (.production .ClassSetCharacter ps e cs)) :
    (compileClassSetString (.production .ClassSetCharacter ps e cs)).isSome = true := by
  have ok := char_value (m := .unicodeSets) rfl a.1.1
  change ((classCharacter .unicodeSets _).bind fun p => some [p]).isSome = true
  exact Leaf.bind ok (fun _ => rfl)

theorem string_result (tag : nt = .ClassString ∨ nt = .NonEmptyClassString)
    (mem : r ∈ productions {} nt) (cs : Parts k r.rhs xs) :
    (compileClassSetString (.production nt ts ρ xs)).isSome = true := by
  rcases tag with rfl|rfl
  · change _ ∈ rulesClassString at mem
    rcases List.mem_cons.mp mem with rfl|last
    · cases cs;rfl
    cases List.mem_singleton.mp last
    cases cs with | call h tail => cases tail; exact h
  change _ ∈ rulesNonEmptyClassString at mem
  cases List.mem_singleton.mp mem
  cases cs with
  | call head tail =>
    have a := character_string head
    cases tail with
    | skip last => cases last;exact a
    | take next =>
      cases next with
      | call rest last =>
        cases last
        unfold compileClassSetString
        rw [folded]
        dsimp only [Node.symbol,Node.children,List.map_cons,List.map_nil,Option.bind_eq_bind]
        exact Leaf.bind a fun _ => Leaf.bind rest fun _ => rfl

theorem disjunction (mem : r ∈ productions {} .ClassStringDisjunctionContents)
    (sets : k.sets = true) (cs : Parts k r.rhs xs) :
    Total k (.production .ClassStringDisjunctionContents ts ρ xs) := by
  have ok (ps : List CodePoint) : (classStringSet (mode k) ps).isSome = true := by
    rw [mode,ite_eq_left sets];rfl
  change _ ∈ rulesClassStringDisjunctionContents at mem
  rcases List.mem_cons.mp mem with rfl|last
  · cases cs with
    | call h last =>
      cases last
      intro ic
      change ((compileClassSetString _).bind (classStringSet (mode k))).isSome = true
      exact Leaf.bind h ok
  cases List.mem_singleton.mp last
  cases cs with
  | call h tail =>
    cases tail with
    | chars next =>
      cases next with
      | call rest last =>
        cases last
        intro ic
        unfold compileToCharSet compileToCharSetWith
        rw [folded]
        dsimp only [Node.symbol,Node.children,List.map_cons,List.map_nil,Option.bind_eq_bind]
        exact Leaf.bind h fun _ => Leaf.bind (ok _) fun _ => Leaf.bind (rest ic) fun _ => rfl

end Ecma262.RegExp.Reader.Leaf
