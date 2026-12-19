module

public import Ecma262.Grammar.TokenAudit.FastIdentifier.Names

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.RawName
open LexicalAudit
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

/-- Avoid a full negative UCD range lookup for the usual ASCII separators.
The optimization is checked exhaustively against both Unicode predicates. -/
def ascii (start : Bool) (n : Nat) : Bool :=
  n == 36 || n == 95 || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
    (!start && 48 ≤ n && n ≤ 57)

private theorem ascii_checked (start : Bool) :
    (List.range 128).all (fun n =>
      ascii start n == identifierCharAllowed start (Fin.ofNat 0x110000 n)) = true := by
  cases start <;> decide +kernel

def allowed (start : Bool) (p : CodePoint) : Bool :=
  if p.val < 128 then ascii start p.val else identifierCharAllowed start p

theorem allowed_eq (start : Bool) (p : CodePoint) :
    allowed start p = identifierCharAllowed start p := by
  unfold allowed
  split
  · rename_i lt
    have ok := beq_iff_eq.mp (List.all_eq_true.mp (ascii_checked start) _ (List.mem_range.mpr lt))
    have rep : Fin.ofNat 0x110000 p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
    rwa [rep] at ok
  · rfl

end Ecma262.Grammar.TokenAudit.RawName
