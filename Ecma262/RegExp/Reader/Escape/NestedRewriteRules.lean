module

public import Ecma262.RegExp.Reader.Escape.NestedRewriteMetadata

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.NestedRewrite
open Grammar PatternGrammar Respell Respell.Mixed Respell.Mixed.Context UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

variable {ts rest part : Grammar.Stream} {ps : Source} {nt : NT} {r : Rule} {c : Config}
    {ρ : Env} {body : List Atom} {k : Context} {n : Nat}

def passes : List Argument → Bool
  | [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups] => true
  | _ => false

def supported : Atom → Bool
  | .chars text => stable text
  | .call nt args => if active nt then passes args else opaqueNT nt
  | .opt (.call .GroupSpecifier _) => true
  | _ => false

theorem option (a : Atom) (allowed : supported (.opt a) = true) : supported a = true := by
  unfold supported at allowed; split at allowed <;> try contradiction
  rename_i eq; cases eq; rfl

theorem forwards {args : List Argument} (read : supported (.call nt args) = true)
    (act : active nt = true) : args = pass := by
  change (if active nt then passes args else opaqueNT nt) = true at read
  rw [ite_eq_left act] at read
  unfold passes at read
  split at read <;> first | rfl | contradiction

theorem main_rule (main : (c.annexB && !c.unicodePattern) = false)
    (a : active nt = true) (mem : r ∈ productions c nt) : r ∈ productions {} nt := by
  have known : UnicodeDisplay.role nt ≠ .unknown := by
    unfold active at a;split at a <;> first | decide | contradiction
  rwa [UnicodeDisplay.main_rules main known] at mem

theorem notClass (d : Chart.D c ρ [.call .CharacterClass [.pass .UnicodeMode,.pass .UnicodeSetsMode]]
    ts rest) (free : Free ts) : False := by
  cases d with
  | call mem _ sub _ _ =>
    have bad := unblocked sub free
    change _ ∈ rulesCharacterClass at mem
    rcases List.mem_cons.mp mem with rfl|last
    · contradiction
    cases List.mem_singleton.mp last;contradiction

theorem inspect (act : active nt = true) (mem : r ∈ productions {} nt)
    (d : Chart.D c ρ r.rhs ts rest) (free : Free ts) :
    (nt = .Atom ∧ r.rhs = [.call .PatternCharacter []]) ∨
    (r.rhs.all regular = true ∧ r.rhs.all supported = true ∧ r.check = .always) := by
  have allowed := unblocked d free
  unfold active at act
  split at act <;> try contradiction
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
  all_goals first | exact .inr ⟨rfl,rfl,rfl⟩ | exact .inl ⟨rfl,rfl⟩ | contradiction | exact (notClass d free).elim

private theorem point (d : Chart.D c ρ [.call .SourceCharacter []] (part ++ ts) ts) :
    ∃ p, part = input [p] ∧ d.forest = [basic .SourceCharacter [p] [.terminal (input [p])]] := by
  have span := List.append_cancel_right d.forest_span
  suffices h : ∃ p, d.forest = [basic .SourceCharacter [p] [.terminal (input [p])]] by
    obtain ⟨p,eq⟩ := h
    rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil] at span
    exact ⟨p,span.symm,eq⟩
  clear span
  generalize part ++ ts = src at d
  cases d with
  | call mem _ sub _ next =>
    cases next
    change _ ∈ ([⟨[],[.char .any],.always⟩] : List Rule) at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,eq⟩ := Inverse.source sub
    have piece := List.append_cancel_right sub.forest_span
    rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil] at piece
    refine ⟨p,?_⟩
    change [Node.production .SourceCharacter _ baseEnv sub.forest] = _
    rw [eq,←piece];rfl

theorem original (d : Chart.D c ρ [.call .PatternCharacter []] (part ++ ts) ts) :
    ∃ p, part = input [p] ∧ d.forest = [rawNode p baseEnv] ∧ [p.val] ∉ SyntaxCharacter := by
  have span := List.append_cancel_right d.forest_span
  suffices h : ∃ p, d.forest = [rawNode p baseEnv] ∧ [p.val] ∉ SyntaxCharacter by
    obtain ⟨p,eq,plain⟩ := h
    rw [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil] at span
    exact ⟨p,span.symm,eq,plain⟩
  clear span
  generalize part ++ ts = src at d
  cases d with
  | call mem _ sub guard next =>
    cases next
    change _ ∈ ([⟨[],[.call .SourceCharacter []],.exclude SyntaxCharacter⟩] : List Rule) at mem
    cases List.mem_singleton.mp mem
    obtain ⟨p,rfl,eq⟩ := point sub
    refine ⟨p,?_,?_⟩
    · change [Node.production .PatternCharacter _ baseEnv sub.forest] = _
      rw [eq]
    change (!SyntaxCharacter.contains [p.val]) = true at guard
    simpa using guard

end Ecma262.RegExp.Reader.NestedRewrite
