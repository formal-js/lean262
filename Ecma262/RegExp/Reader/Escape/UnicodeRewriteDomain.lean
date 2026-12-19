module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteSelection

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace Domain

def Full (node : Node) : Prop :=
  ∀ root a path, (describe root a node path).isSome = true

def Part (nt : NT) (node : Node) : Prop :=
  match nt with
  | .Pattern | .Disjunction | .Alternative | .Term | .Assertion | .Atom => Full node
  | .AtomEscape => ∀ ts e op, Full (.production .Atom ts e [.terminal op,node])
  | .CharacterClass => ∀ ts e, Full (.production .Atom ts e [node])
  | _ => True

/-- Track the children needed by describe. The terminal spelling and
parameters are unrestricted here, because this proof concerns its
domain and does not replace any of the certified computations. -/
inductive Children : List Atom → List Node → Prop
  | nil : Children [] []
  | call {nt args part e cs rest ns} :
      Part nt (.production nt part e cs) → Children rest ns →
      Children (.call nt args :: rest) (.production nt part e cs :: ns)
  | chars {text ts rest ns} : Children rest ns → Children (.chars text :: rest) (.terminal ts :: ns)
  | word {ws ts rest ns} : Children rest ns → Children (.word ws :: rest) (.terminal ts :: ns)
  | char {c ts rest ns} : Children rest ns → Children (.char c :: rest) (.terminal ts :: ns)
  | look {b as rest ns} : Children rest ns → Children (.look b as :: rest) ns
  | noLT {rest ns} : Children rest ns → Children (.noLT :: rest) ns
  | skip {a rest ns} : Children rest ns → Children (.opt a :: rest) ns
  | take {a rest ns} : Children (a :: rest) ns → Children (.opt a :: rest) ns
  | token {nt args t cs rest ns} : Children rest ns → Children (.token nt args :: rest) (.token nt t cs :: ns)

theorem good_bind {α β : Type} {x : Option α} {f : α → Option β}
    (head : x.isSome = true) (next : ∀ a, (f a).isSome = true) : (x.bind f).isSome = true := by
  obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp head
  exact next a

variable {nt : NT} {r : Rule} {ns : List Node} {ts : Grammar.Stream} {e : Env}

/-- Every rule used by a production inspected by describe falls within
its domain, for every root and capture path. -/
theorem production (mem : r ∈ productions {} nt) (cs : Children r.rhs ns) :
    Part nt (.production nt ts e ns) := by
  unfold Part
  split <;> try exact True.intro
  all_goals
    first
    | change r ∈ rulesPattern at mem
    | change r ∈ rulesDisjunction at mem
    | change r ∈ rulesAlternative at mem
    | change r ∈ rulesTerm at mem
    | change r ∈ rulesAssertion at mem
    | change r ∈ rulesAtom at mem
    | change r ∈ rulesAtomEscape at mem
    | change r ∈ rulesCharacterClass at mem
  all_goals
    simp only [rulesPattern,rulesDisjunction,rulesAlternative,rulesTerm,rulesAssertion,rulesAtom,
      rulesAtomEscape,rulesCharacterClass,List.mem_cons,List.not_mem_nil,or_false] at mem
    repeat' (first | (rcases mem with rfl | mem) | cases mem)
  all_goals
    cases cs <;> repeat' (rename_i more; change Children _ _ at more; cases more)
  all_goals
    try simp only [Part] at *
    intros
    first | apply_assumption | skip
  all_goals
    try unfold Full at *
    intros
    rw [describe]
    try simp only [Option.bind_eq_bind,Option.pure_def]
    repeat' first | rfl | apply good_bind | (intro) | apply_assumption


variable {c : Config} {ρ : Env} {body : List Atom} {rest : Grammar.Stream}

private theorem other (node : Node) (unk : UnicodeDisplay.role nt = .unknown) :
    Part nt node := by
  cases nt <;> first | exact True.intro | contradiction

theorem forest (main : (c.annexB && !c.unicodePattern) = false)
    (d : Chart.D c ρ body ts rest) : Children body d.forest := by
  induction d with
  | done => exact .nil
  | chars _ _ ih => exact .chars ih
  | word _ _ ih => exact .word ih
  | char _ _ ih => exact .char ih
  | noLT _ _ ih => exact .noLT ih
  | look _ _ ih => exact .look ih
  | skip _ ih => exact .skip ih
  | take _ ih => exact .take ih
  | token _ _ _ ih => exact .token ih
  | @call nt _ _ _ _ _ _ _ mem _ _ _ _ ih next =>
    apply Children.call _ next
    by_cases h : UnicodeDisplay.role nt = .unknown
    · exact other _ h
    rw [UnicodeDisplay.main_rules main h] at mem
    exact production mem ih

theorem total (main : (c.annexB && !c.unicodePattern) = false)
    {args : List Argument} (d : Parse c .Pattern args ts) (annex : Bool) :
    (shape annex (root d)).isSome = true := by
  have cert := forest main d
  rw [Reader.root_forest] at cert
  have head {n} (cs : Children [.call .Pattern args] [n]) : Full n := by
    cases cs with | call h _ => exact h
  rw [shape,Option.isSome_map]
  exact head cert _ _ _

theorem present {slots : Slots} (uni : Unicode slots.flags)
    (parsed : Escape.parses slots slots.source slots.pattern) :
    (shape slots.annexB slots.pattern).isSome = true := by
  obtain ⟨_,d,_,eq,_⟩ := (accepted_iff uni parsed _ _).mp parsed
  rw [← eq]
  exact total (by simp [config]) d _

end Domain

end Ecma262.RegExp.Reader.UnicodeRewrite
