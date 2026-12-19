module

public import Ecma262.Grammar.TokenAudit.Punctuation
public import Ecma262.Grammar.Chart.Lexer.Longest

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastPunctuation
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def heads : List Nat :=
  [33,37,38,40,41,42,43,44,45,46,47,58,59,60,61,62,63,91,93,94,123,124,125,126]

def div (g : Goal) := (extra g).contains .DivPunctuator
def brace (g : Goal) := (extra g).contains .RightBracePunctuator

def comments : List (List Nat) := [[47,42],[47,47],[60,33,45,45],[45,45,62]]

/-- Test a spelling left to right, stopping at the first mismatch. -/
def initial : List Nat → Source → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, p :: ps => x == p.val && initial xs ps

theorem initial_iff {word : List Nat} {src : Source} :
    initial word src = true ↔ (src.take word.length).map Fin.val = word := by
  induction word generalizing src with
  | nil => simp [initial]
  | cons x xs ih =>
    cases src with
    | nil => simp [initial]
    | cons p ps => simp [initial,ih,eq_comm (a := x)]

theorem begins {word : List Nat} {src : Source} :
    initial word src = true ↔ ∃ part rest : Source, src = part ++ rest ∧ part.map Fin.val = word := by
  rw [initial_iff]
  constructor
  · intro h; exact ⟨_,_,(List.take_append_drop _ _).symm,h⟩
  · rintro ⟨part,rest,rfl,rfl⟩
    rw [List.length_map,List.take_left]

/-- A short guard. HTML open/close spellings conservatively take the
ordinary chart even outside Annex B and at noninitial positions. -/
def clean (g : Goal) (p : CodePoint) (tail : Source) : Bool :=
  (p.val != 47 || div g) && (p.val != 125 || brace g) &&
  (p.val != 46 || !decimal tail) && !(comments.any fun w => initial w (p :: tail))

structure Safe (g : Goal) (p : CodePoint) (tail : Source) : Prop where
  first : p.val ∈ heads
  slash : p.val = 47 → div g
  curly : p.val = 125 → brace g
  point : p.val = 46 → decimal tail = false
  clean : ∀ w ∈ comments, initial w (p :: tail) = false

theorem safe {g : Goal} {p : CodePoint} {tail : Source} (first : p.val ∈ heads)
    (ok : clean g p tail) : Safe g p tail := by
  simp only [clean,Bool.and_eq_true,Bool.or_eq_true_iff,bne_iff_ne,Bool.not_eq_true',
    List.any_eq_false] at ok
  exact ⟨first,fun eq => ok.1.1.1.resolve_left (by simp [eq]),
    fun eq => ok.1.1.2.resolve_left (by simp [eq]),
    fun eq => ok.1.2.resolve_left (by simp [eq]),fun w mem => by simpa using ok.2 w mem⟩

/-- DecimalDigits, even in the recursive separator productions, must
begin by consuming an ASCII digit. The proof applies to all arguments. -/
def digitHead : List Atom → Bool
  | .chars (n :: _) :: _ => 48 ≤ n && n ≤ 57
  | .call nt _ :: _ => nt == .DecimalDigits || nt == .DecimalDigit
  | _ => false

private theorem digit_rule {c : Config} {nt : NT} {r : Rule}
    (first : digitHead (.call nt args :: body)) (row : r ∈ productions c nt) :
    digitHead r.rhs := by
  simp only [digitHead,Bool.or_eq_true_iff,beq_iff_eq] at first
  have all : (productions c nt).all (fun r => digitHead r.rhs) = true := by
    rcases first with rfl|rfl <;> rfl
  exact List.all_eq_true.mp all _ row

theorem digits {c : Config} (d : Derivation c (productions c) env body ts rest)
    (first : digitHead body) {src : Source} (eq : ts = input src) : decimal src := by
  induction d with
  | chars e _ _ =>
    subst_vars
    rename_i ps _ _
    cases src with
    | nil => cases ps <;> contradiction
    | cons p tail =>
      cases ps with
      | nil => contradiction
      | cons q qs =>
        have h : q = p := by simpa [input] using congrArg (fun t : Token => t.text) (List.cons.inj eq).1
        subst q
        exact first
  | call row _ _ _ _ ih _ =>
    exact ih (digit_rule first row) eq
  | _ => contradiction

end Ecma262.Grammar.TokenAudit.FastPunctuation
