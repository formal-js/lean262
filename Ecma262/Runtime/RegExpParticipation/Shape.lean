module

public import Ecma262.Runtime.RegExpParticipation.Intervals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpParticipation
open Grammar RegExp
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {node child tree x y : Node} {i j k b l n : Nat}
    {path p q : List Nat} {name : JSString} {m : Mode} {d : Direction}

open PatternGrammar.Priority
variable {c : Config} {e : Env} {ts rest : Grammar.Stream} {r : Rule}

def Capturing (node : Node) :=
  (node.symbol = some .Atom ∨ node.symbol = some .ExtendedAtom) →
  (node.children.length = 3 ∨ node.children.length = 4) → isCapturingGroup node = true

inductive Shaped : Node → Prop
  | ok {node : Node} (captures : Capturing node)
      (name : node.symbol = some .GroupSpecifier → node.contains .GroupName = true)
      (below : ∀ x ∈ node.children, Shaped x) : Shaped node

theorem Shaped.captures (s : Shaped node) : Capturing node := by cases s;assumption
theorem Shaped.named (s : Shaped node) (tag : node.symbol = some .GroupSpecifier) :
    node.contains .GroupName = true := by cases s;solve_by_elim
theorem Shaped.descend (s : Shaped node) (atIndex : node.children[k]? = some x) : Shaped x := by
  cases s with | ok _ _ below => exact below x (List.mem_of_getElem? atIndex)

private theorem atom (span : Grammar.Stream) (d : Derivation c (productions c) e r.rhs ts rest)
    (mem : r ∈ productions c .Atom) :
    Capturing (.production .Atom span e d.forest) := by
  change _ ∈ rulesAtom at mem
  simp only [rulesAtom,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    repeat' first
      | exact fun _ _ => rfl
      | solve | simp [Capturing,Node.children,Derivation.forest]
      | cases d <;> try rename_i d

private theorem extended (span : Grammar.Stream) (d : Derivation c (productions c) e r.rhs ts rest)
    (mem : r ∈ productions c .ExtendedAtom) :
    Capturing (.production .ExtendedAtom span e d.forest) := by
  rw [productions] at mem
  split at mem <;> try contradiction
  simp only [rulesExtendedAtom,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    repeat' first
      | exact fun _ _ => rfl
      | solve | simp [Capturing,Node.children,Derivation.forest]
      | cases d <;> try rename_i d

private theorem specifier (span : Grammar.Stream) (d : Derivation c (productions c) e r.rhs ts rest)
    (mem : r ∈ productions c .GroupSpecifier) :
    (Node.production .GroupSpecifier span e d.forest).contains .GroupName = true := by
  change _ ∈ rulesGroupSpecifier at mem
  simp only [rulesGroupSpecifier,List.mem_singleton] at mem
  subst r
  cases d
  rename_i next
  cases next
  rfl

private theorem branch (span : Grammar.Stream) (d : Derivation c (productions c) e r.rhs ts rest)
    (mem : r ∈ productions c nt) (below : ∀ x ∈ d.forest, Shaped x) :
    Shaped (.production nt span e d.forest) := by
  refine .ok ?_ ?_ below
  · intro tag
    change some nt = some NT.Atom ∨ some nt = some NT.ExtendedAtom at tag
    rcases tag with eq|eq
    · cases eq;exact atom span d mem (.inl rfl)
    · cases eq;exact extended span d mem (.inr rfl)
  · intro tag
    change some nt = some NT.GroupSpecifier at tag
    cases tag
    exact specifier span d mem

private theorem terminal (ts : Grammar.Stream) : Shaped (.terminal ts) :=
  .ok (by simp [Capturing,Node.symbol]) (by intro;contradiction) (by simp [Node.children])

theorem syntax_of (d : Derivation c (productions c) e body ts rest)
    (safe : body.all allowed) : ∀ x ∈ d.forest, Shaped x := by
  induction d with
  | done => simp [Derivation.forest]
  | chars _ _ ih | word _ _ ih | char _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨terminal _,ih (allowed_cons.mp safe).2⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih => exact ih (allowed_cons.mp safe).2
  | take _ ih => exact ih safe
  | call mem _ sub _ _ ih tail =>
    obtain ⟨lex,more⟩ := allowed_cons.mp safe
    exact List.forall_mem_cons.mpr
      ⟨branch _ sub mem (ih (rule_bound lex mem).1),tail more⟩
  | token => contradiction

theorem parsed (d : Parse c .Pattern args ts) : Shaped (root d) := by
  cases d with
  | call mem _ sub _ next =>
    cases next
    exact branch _ sub mem (syntax_of sub (rule_bound (by decide : lexical .Pattern) mem).1)

end Ecma262.Runtime.RegExpParticipation
