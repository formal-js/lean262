module

public import Ecma262.Runtime.SourceAgreement.Localization.Statements.Lists

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites.Headers
open Grammar Layouts Nesting Categories Chains

/-- Outside nested groups a class or function keyword introduces an
expected body, except in property accesses. After extends or new an
opening brace starts an object literal instead of a body. -/
inductive Mode where
  | operand | ordinary | property
  deriving DecidableEq, Repr

structure Cursor where
  level : Int
  mode : Mode
  pending : Int
  deriving DecidableEq, Repr

def shift (s : Cursor) (d : Int) := {s with level := s.level + d}
def raise (s : Cursor) (n : Int) := {s with pending := s.pending + n}

def effect (m : Mode) (k : Categories.Kind) : Mode × Int :=
  if m = .property then (.ordinary,0) else
  match k with
  | .exact [46] | .exact [63,46] => (.property,0)
  | .exact [99,108,97,115,115] | .exact [102,117,110,99,116,105,111,110] => (.ordinary,1)
  | .exact [101,120,116,101,110,100,115] | .exact [110,101,119] => (.operand,0)
  | .exact [123] => (.ordinary,if m = .operand then 0 else -1)
  | _ => (.ordinary,0)

def move (s : Cursor) (d : Int) (k : Categories.Kind) : Cursor :=
  if s.level = 0 then
    let e := effect s.mode k
    ⟨d,e.1,s.pending + e.2⟩
  else shift s d

def permits (s : Cursor) (k : Categories.Kind) :=
  s.level != 0 || decide (0 ≤ (effect s.mode k).2) || decide (0 < s.pending)

def advance (s : Cursor) (t : Token) : Option Cursor :=
  let k := Operators.identify (spellingOf t)
  if permits s k then some (move s (stamp t).1 k) else none

def walk (s : Cursor) : Stream → Option Cursor
  | [] => some s
  | t :: ts => (advance s t).bind (fun q => walk q ts)

theorem append (s : Cursor) (ts us : Stream) :
    walk s (ts ++ us) = (walk s ts).bind (fun q => walk q us) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.cons_append,walk]
    cases advance s t <;> simp [ih]

theorem hidden (above : 0 < s.level) (inside : Enclosure.Nonnegative ts) :
    walk s ts = some (shift s (depth ts)) := by
  have go (q : Cursor) (ys : Stream)
      (h : ∀ a t b, ys = a ++ t :: b → 0 < q.level + depth a) :
      walk q ys = some (shift q (depth ys)) := by
    induction ys generalizing q with
    | nil => simp [walk,shift,depth]
    | cons t ys ih =>
      have nz : q.level ≠ 0 := by
        have hit := h [] t ys rfl
        change 0 < q.level + 0 at hit
        omega
      have step : advance q t = some (shift q (stamp t).1) := by simp [advance,permits,move,nz]
      have rest := ih (shift q (stamp t).1) (by
        intro a u b e
        have hit := h (t :: a) u b (by rw [e];rfl)
        rw [cons,←Int.add_assoc] at hit
        exact hit)
      simp only [walk,step,Option.bind,rest,cons]
      simp [shift,Int.add_assoc]
  apply go
  intro a t b e
  have low := inside a t b e
  omega

/-- A row summary is valid at every nonnegative offset of the pending
body counter. The initial declaration header itself starts at -1. -/
def Reads (s t : Cursor) (xs : Stream) :=
  ∀ n : Int, 0 ≤ n → walk (raise s n) xs = some (raise t n)

theorem Reads.trans (a : Reads s t xs) (b : Reads t u ys) : Reads s u (xs ++ ys) := by
  intro n hn
  rw [append,a n hn]
  exact b n hn

theorem Reads.word (ok : permits s (Operators.identify (spellingOf t))) :
    Reads s (move s (stamp t).1 (Operators.identify (spellingOf t))) [t] := by
  intro n hn
  have yes : permits (raise s n) (Operators.identify (spellingOf t)) := by
    simp only [permits,Bool.or_eq_true,decide_eq_true_eq] at ok ⊢
    simp only [raise]
    exact ok.imp_right (by omega)
  simp only [walk,advance,yes,ite_true,Option.bind]
  unfold move raise
  simp only
  split <;> simp [shift,Int.add_right_comm]

theorem Reads.hidden (above : 0 < s.level) (syn : LexicalAudit.syntactic nt)
    (p : Licensed c nt env ts rest xs) : Reads s (shift s (delta nt)) ts := by
  intro n _
  rw [Headers.hidden (s := raise s n) above (Enclosure.nonnegative syn p),(summary p syn).balance]
  rfl

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites.Headers
