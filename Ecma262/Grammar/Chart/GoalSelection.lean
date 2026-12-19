module

public import Ecma262.Grammar.Chart.Prefix.Relation
public import Ecma262.Grammar.Chart.Probes

@[expose] public section

namespace Ecma262.Grammar.Chart

namespace GoalSelection

/-- The chart starts at the syntactic goal. No restriction on the role
of the reached token or on its line-terminator annotation is imposed. -/
abbrev root (goal : NT) (args : List Argument) (before : Stream) : Prefix.Point :=
  ⟨fun _ => false,.other,[.call goal args],before,none⟩

abbrev Ask (ε : Type) (c : Config) (goal : NT) (args : List Argument) (before : Stream) :=
  (t : Token) → (test : Prefix.Filter) →
    Except ε (Decidable (Prefix.Reached c t [] test (root goal args before)))

def select (nt : NT) : Prefix.Filter := fun _ kind => kind == some nt

variable {ε : Type} {c : Config} {goal nt : NT} {args : List Argument} {before : Stream}

theorem reached_iff (t : Token) :
    Prefix.Reached c t [] (select nt) (root goal args before) ↔
      ∃ role gap, ASI.atToken c goal args before t [] role gap (some nt) := by
  constructor
  · rintro ⟨role,gap,kind,reach,ok,_⟩
    have eq : kind = some nt := beq_iff_eq.mp ok
    subst kind
    exact ⟨role,gap,reach⟩
  · rintro ⟨role,gap,reach⟩
    exact ⟨role,gap,some nt,reach,beq_self_eq_true _,rfl⟩

theorem two_queries (syn : LexicalAudit.syntactic goal = true) (kind : Probes.Requested nt) :
    (Prefix.Reached c (Probes.sample nt false) [] (select nt) (root goal args before) ∨
     Prefix.Reached c (Probes.sample nt true) [] (select nt) (root goal args before)) ↔
      ASI.permits c goal args before nt := by
  rw [reached_iff,reached_iff,Probes.permits_iff syn kind]
  simp [Probes.samples]

/-- A proof from the first query suffices. A negative result needs both
refutations. A failed query propagates its own error. -/
def either {p q : Prop} (left : Except ε (Decidable p))
    (right : Unit → Except ε (Decidable q)) : Except ε (Decidable (p ∨ q)) := do
  match ← left with
  | .isTrue hp => return .isTrue (.inl hp)
  | .isFalse np =>
    match ← right () with
    | .isTrue hq => return .isTrue (.inr hq)
    | .isFalse nq => return .isFalse fun h => h.elim np nq

def permitted (syn : LexicalAudit.syntactic goal = true)
    (ask : Ask ε c goal args before) (nt : NT) (kind : Probes.Requested nt) :
    Except ε (Decidable (ASI.permits c goal args before nt)) := do
  let result ← either (ask (Probes.sample nt false) (select nt))
    fun _ => ask (Probes.sample nt true) (select nt)
  return @decidable_of_iff _ _ (two_queries syn kind) result

end GoalSelection

open GoalSelection

/-- Decide both lexical-context bits with at most six fixed-token chart
queries. At the start of input chooseGoal always uses the initial goal. -/
def selectGoal {ε : Type} {c : Config} {goal : NT} {args : List Argument}
    (syn : LexicalAudit.syntactic goal = true) (before : Stream) (first : Bool)
    (ask : Ask ε c goal args before) :
    Except ε {p : Bool × Bool // ASI.lexicalContext c goal args before first p.1 p.2} := do
  if initial : first then return ⟨(false,false),.inl initial⟩
  let regexp ← permitted syn ask .RegularExpressionLiteral (.inl rfl)
  let template ← either (permitted syn ask .TemplateMiddle (.inr (.inl rfl)))
    fun _ => permitted syn ask .TemplateTail (.inr (.inr rfl))
  return ⟨(@decide _ regexp,@decide _ template),.inr ⟨decide_eq_true_iff,decide_eq_true_iff⟩⟩

end Ecma262.Grammar.Chart
