module

public import Ecma262.RegExp.Reader.Escape.EscapedRewritePlan

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.EscapedRewrite
open Grammar PatternGrammar Respell Respell.Mixed Mixed.Context UnicodeRewrite UnicodeDisplay NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The only retained-source restriction. The slash of a Unicode class
may be raw, and escaped delimiters in a class are allowed. This is a
check on the actual CharacterClass span, including nested /v classes. -/
def intact (node : Node) : Bool :=
  node.fold fun n cs =>
    (n.symbol != some .CharacterClass || good .outside n.text) && cs.all id

theorem intact_iff (node : Node) : intact node = true ↔
    (node.symbol = some .CharacterClass → good .outside node.text = true) ∧
    node.children.all intact = true := by
  unfold intact
  rw [folded]
  by_cases h : node.symbol = some .CharacterClass <;> simp [h]

variable {c : Config} {ρ : Env} {nt : NT} {r : Rule} {args : List Argument}
    {part ts rest : Grammar.Stream} {xs : List Node}

abbrev escapeBody := [Atom.chars [92],.call .AtomEscape atomArgs]
abbrev classBody := [Atom.call .CharacterClass [.pass .UnicodeMode,.pass .UnicodeSetsMode]]

def nested : Atom → Bool
  | .chars text => good .outside text && walk .outside text == .outside
  | .call n a => if active n then passes a else metadata n
  | .opt (.call .GroupSpecifier _) => true
  | _ => false

theorem optional {a : Atom} (ok : nested (.opt a)) : nested a := by
  unfold nested at ok
  split at ok <;> try contradiction
  rename_i eq;cases eq;rfl

theorem unfoldRule (a : active nt = true) (mem : r ∈ productions {} nt) :
    (nt = .Atom ∧ r.rhs = [.call .PatternCharacter []]) ∨
    (nt = .Atom ∧ (r.rhs = escapeBody ∨ r.rhs = classBody)) ∨
    (r.rhs.all regular = true ∧ r.rhs.all nested = true ∧ r.check = .always) := by
  unfold active at a
  split at a <;> try contradiction
  all_goals
    first
    | change r ∈ rulesPattern at mem
    | change r ∈ rulesDisjunction at mem
    | change r ∈ rulesAlternative at mem
    | change r ∈ rulesTerm at mem
    | change r ∈ rulesAssertion at mem
    | change r ∈ rulesAtom at mem
  all_goals
    simp only [rulesPattern,rulesDisjunction,rulesAlternative,rulesTerm,rulesAssertion,rulesAtom,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    repeat' (first | (rcases mem with rfl | mem) | cases mem)
  all_goals first | exact .inr (.inr ⟨rfl,rfl,rfl⟩) | exact .inl ⟨rfl,rfl⟩ |
    exact .inr (.inl ⟨rfl,.inl rfl⟩) | exact .inr (.inl ⟨rfl,.inr rfl⟩)

theorem metadata_valid (main : (c.annexB && !c.unicodePattern) = false)
    (m : metadata nt = true) (d : Chart.D c ρ [.call nt args] (part ++ rest) rest) :
    Valid .outside (spelling part) .outside := by
  rw [← List.append_cancel_right d.forest_span]
  apply protected_body main d
  unfold metadata at m;split at m <;> first | rfl | contradiction

private theorem fixed_escape (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ escapeBody (part ++ rest) rest) :
    Edit (.production .Atom part ρ d.forest) (.production .Atom part ρ d.forest) := by
  refine ⟨.fixed _,?_⟩
  generalize part ++ rest = start at d
  cases d with
  | chars _ next =>
    cases next with
    | call mem _ sub _ after =>
      cases after
      have cs := Domain.forest main sub
      rw [main_rules main (by decide)] at mem
      change _ ∈ rulesAtomEscape at mem
      simp only [rulesAtomEscape,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      all_goals
        simp only [Derivation.forest]
        generalize sub.forest = ns at cs ⊢
        cases cs <;> repeat' (rename_i more; change Domain.Children _ _ at more;cases more)
        intro a b annex path fam _ _
        first | rfl | (rw [describe,describe]; simp only [Option.map_some,fam.indices])

private theorem fixed_class (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ classBody (part ++ rest) rest) :
    Edit (.production .Atom part ρ d.forest) (.production .Atom part ρ d.forest) ∧
    (intact (.production .Atom part ρ d.forest) → good .outside (spelling part)) := by
  have span := List.append_cancel_right d.forest_span
  generalize part ++ rest = start at d
  cases d with
  | call mem _ sub _ after =>
    cases after
    simp only [Derivation.forest,List.flatMap_cons,Node.span,List.flatMap_nil,List.append_nil] at span
    subst part
    constructor
    · refine ⟨.fixed _,?_⟩
      have cs := Domain.forest main sub
      change _ ∈ rulesCharacterClass at mem
      simp only [rulesCharacterClass,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      all_goals
        simp only [Derivation.forest]
        generalize sub.forest = ns at cs ⊢
        cases cs <;> repeat' (rename_i more; change Domain.Children _ _ at more;cases more)
        intros;rfl
    intro good
    have child := (intact_iff _).mp good
    exact ((intact_iff _).mp (Bool.and_eq_true_iff.mp child.2).1).1 rfl


theorem preserve (main : (c.annexB && !c.unicodePattern) = false)
    (mode : ρ .UnicodeMode = true) (body : List Atom) (form : body = escapeBody ∨ body = classBody)
    (d : Chart.D c ρ body (part ++ rest) rest)
    (can : intact (.production .Atom part ρ d.forest)) :
    Edit (.production .Atom part ρ d.forest) (.production .Atom part ρ d.forest) ∧
      Valid .outside (spelling part) .outside := by
  rcases form with rfl|rfl
  · refine ⟨fixed_escape main d,?_⟩
    rw [← List.append_cancel_right d.forest_span]
    exact protected_body main d (by rw [mode];rfl)
  · obtain ⟨same,good⟩ := fixed_class main d
    have endState := UnicodeDisplay.sound main d .outside
    rw [List.append_cancel_right d.forest_span] at endState
    exact ⟨same,good can,List.mem_singleton.mp endState⟩

theorem head_mode (k : Context) (u : k.unicode = true) (n : Nat) :
    bindArgs (cfgN k n) k.env pass .UnicodeMode = true := by
  obtain ⟨a,b,c,h⟩ := k
  cases b <;> cases c <;> first | contradiction | rfl

end Ecma262.RegExp.Reader.EscapedRewrite
