module

public import Ecma262.Runtime.ParseDecision

@[expose] public section

namespace Ecma262.Runtime.Runner
open Grammar

/-- A finite table of independently checked successful or failed parses
allows the runner to consume actual grammar derivations at runtime. A cache
miss cannot be interpreted as invalid source. -/
inductive Verdict (cfg : Config) (goal : NT) (args : List Argument) (source : Source) where
  | parsed (tree : Node) (accepted : ASI.RefinedText cfg goal args source tree)
  | rejected (bad : ¬ ∃ tree, ASI.RefinedText cfg goal args source tree)

/-- Each answer must carry the required evidence for the exact query.
A search diagnostic does not imply that any ECMAScript error occurred. -/
abbrev ParseReader := (cfg : Config) → (goal : NT) → (args : List Argument) → (source : Source) →
  Except String (Verdict cfg goal args source)

structure Entry where
  cfg : Config
  goal : NT
  args : List Argument
  source : Source
  verdict : Verdict cfg goal args source

deriving instance DecidableEq for Grammar.Config
deriving instance DecidableEq for Grammar.Argument

def lookup (cfg : Config) (goal : NT) (args : List Argument) (source : Source) :
    List Entry → Option (Verdict cfg goal args source)
  | [] => none
  | e :: es =>
    if h : e.cfg = cfg ∧ e.goal = goal ∧ e.args = args ∧ e.source = source then
      some (h.1 ▸ h.2.1 ▸ h.2.2.1 ▸ h.2.2.2 ▸ e.verdict)
    else lookup cfg goal args source es

theorem lookup_head (e : Entry) (es : List Entry) :
    lookup e.cfg e.goal e.args e.source (e::es) = some e.verdict := by
  simp [lookup]

end Ecma262.Runtime.Runner
