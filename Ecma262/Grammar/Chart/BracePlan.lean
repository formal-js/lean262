module

public import Ecma262.Grammar.Chart.Batch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.Recovery

/- A prediction about a token, never a grammar decision. An opening
brace after an expression introducer is more likely an object than a
statement block. A matching close can itself end a return expression. -/
private def literal (prev : Option Token) : Bool :=
  prev.any fun t => [[61],[58],[44],[40],[91],[114,101,116,117,114,110],
    [116,104,114,111,119]].contains (t.text.map Fin.val)

private def ends (t : Token) : Bool :=
  match t.text.head? with
  | none => false
  | some p => decide (48 ≤ p.val ∧ p.val ≤ 57 ∨ 65 ≤ p.val ∧ p.val ≤ 90 ∨
      97 ≤ p.val ∧ p.val ≤ 122 ∨ 128 ≤ p.val ∨ [34,36,39,41,93,95,96].contains p.val)

private def predict (first : Nat) :
    Stream → Nat → List Bool → Option Token → List Nat → List Nat
  | [], _, _, _, acc => acc
  | t :: ts, i, stack, prev, acc =>
    let close := t.text == [125]
    let value := close && stack.head?.getD false
    let next := if close then stack.drop 1 else
      if t.text == [123] then literal prev :: stack else stack
    let mark := ts.head?.any fun u =>
      (u.text == [125] && !(next.head?.getD false) && (value || ends t)) ||
        (value && u.lineBefore && ends u)
    let acc := if first == i+1 || (first < i+1 && mark) then (i+1)::acc else acc
    predict first ts (i+1) next (some t) acc

/-- Group repeated block ends, including those on the same line. The
original chart provides the first site. Each guessed semicolon still
requires the full left-to-right insertion proof in attempt. -/
def bracePlan (ts : Stream) (first : Nat) := predict first ts 0 [] none []

def repair (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel retries : Nat)
    (tokens : Stream) (first : Nat) : Option (Reading c goal args src) :=
  let stops := bracePlan tokens first
  if stops.length > retries then
    match attempt c goal args syn src fuel 1 stops with
    | some hit => some hit
    | none => retry c goal args syn src fuel retries tokens first
  else retry c goal args syn src fuel retries tokens first

end Ecma262.Grammar.Chart.Recovery
