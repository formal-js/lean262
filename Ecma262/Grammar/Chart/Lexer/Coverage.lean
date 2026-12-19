module

public import Ecma262.Grammar.Chart.Requests

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- Completeness is per query and per endpoint. It does not require a
chart to keep multiple derivations with the same endpoint. Soundness of
each individual result is carried by Reply itself. -/
def Covers (c : Config) (q : Query) (xs : List (Reply c q)) : Prop :=
  ∀ (ρ : Env) (nt : NT) (args : List Argument) (ts rest : Stream),
    q = ⟨nt,bindArgs c ρ args,ts⟩ → D c ρ [.call nt args] ts rest →
      ∃ a ∈ xs, a.rest = rest

/-- Failure of a chart check remains separate from a checked empty
answer set. Only the latter can give negative lexical evidence. -/
abbrev Lookup (c : Config) (ε : Type) :=
  (q : Query) → Except ε { xs : List (Reply c q) // Covers c q xs }

end Ecma262.Grammar.Chart
