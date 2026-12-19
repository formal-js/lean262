module

public import Ecma262.Grammar.Chart.Prefix.Walk

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Control
open LexicalAudit Chart.Prefix.Levels

/-- The only keywords heading productions where a regexp can directly
follow a right parenthesis. Control comes from terminals in the grammar,
including the extra await in a for-await-of statement. -/
private def starts (text : List Nat) : Bool :=
  [[105,102],[119,104,105,108,101],[102,111,114],[119,105,116,104]].contains text

private def keyword : Stream → Bool
  | [] => false
  | x :: xs => starts (x.text.map Fin.val) ||
    (x.text.map Fin.val == [97,119,97,105,116] &&
      xs.head?.any fun t => starts (t.text.map Fin.val))

/-- Search backwards from immediately before the closing parenthesis.
Names, comments, strings, templates and regexp bodies are whole tokens. -/
private def scan : Stream → Int → Bool
  | [], _ => false
  | t :: ts, n =>
    if n == 0 && t.text.map Fin.val == [40] then keyword ts
    else scan ts (n - (label .paren t).2)

def possible (before : Stream) := scan before.reverse.tail 0

private theorem append_keyword (hit : keyword ts = true) : keyword (ts ++ more) = true := by
  rcases ts with _|⟨x,_|⟨y,ys⟩⟩
  · contradiction
  · have h : starts (x.text.map Fin.val) = true := by simpa [keyword] using hit
    simp [keyword,h]
  · exact hit

private theorem append_scan (hit : scan ts n = true) : scan (ts ++ more) n = true := by
  induction ts generalizing n with
  | nil => contradiction
  | cons t ts ih =>
    rw [scan] at hit
    rw [List.cons_append,scan]
    split at hit
    · rename_i yes
      rw [ite_eq_left yes]
      exact append_keyword hit
    · rename_i no
      rw [ite_eq_right no]
      exact ih hit

theorem suffix_clear (safe : possible (part ++ tail) = false) : possible tail = false := by
  cases tail with
  | nil => rfl
  | cons x xs =>
    apply Bool.eq_false_iff.mpr
    intro bad
    have nonempty : (x::xs).reverse ≠ [] := by simp
    unfold possible at safe bad
    rw [List.reverse_append,List.tail_append_of_ne_nil nonempty,append_scan bad] at safe
    contradiction

/-- A balanced subexpression has no effect on the reversed search. -/
private theorem rewind (w : Walk .paren i j ts) (rest : Stream) :
    scan (ts.reverse ++ rest) j = scan rest i := by
  induction w generalizing rest with
  | nil => rfl
  | @cons t i j ts nonneg _ ih =>
    have no : ¬((i + (label .paren t).2 == 0 && t.text.map Fin.val == [40]) = true) := by
      rintro h
      obtain ⟨eq,left⟩ := Bool.and_eq_true_iff.mp h
      rw [beq_iff_eq] at eq left
      simp [label,left,physical] at nonneg eq
      omega
    rw [List.reverse_cons,List.append_assoc,ih,List.singleton_append,scan,ite_eq_right no,Int.add_sub_cancel]

/-- A direct closing parenthesis in the current production, reached
after a possibly empty sequence of completed sibling symbols. -/
inductive EndsHere (c : Config) (env : Env) (rest : Stream) : List Atom → Stream → Prop
  | stop (right : t.text.map Fin.val = [41]) : EndsHere c env rest (.word [41] :: rhs) [t]
  | next (left : Derives c env [a] (part ++ (suffix ++ rest)) (suffix ++ rest))
      (right : EndsHere c env rest rhs suffix) :
      EndsHere c env rest (a :: rhs) (part ++ suffix)

def paren : Atom → Bool | .word [41] => true | _ => false

private theorem marked (hit : EndsHere c env rest rhs ts) : rhs.any paren = true := by
  induction hit with
  | stop => rfl
  | next _ _ ih => simp [ih]

private def interior : List Atom → Bool
  | [] => false
  | a :: rhs =>
    if paren a then !rhs.any paren else
      neutral .paren a && action .paren a == (0,0) && interior rhs

private def shape : List Atom → Bool
  | .word [40] :: rhs => interior rhs
  | _ => false

def guarded : List Atom → Bool
  | .word x :: .word [97,119,97,105,116] :: rhs => starts x && shape rhs
  | .word x :: rhs => starts x && shape rhs
  | _ => false

private theorem inside (hit : EndsHere c env rest rhs ts)
    (syntaxOK : rhs.all syntaxAtoms = true)
    (ok : interior rhs = true) : ∃ part t, ts = part ++ [t] ∧ Walk .paren 0 0 part := by
  induction hit with
  | stop => exact ⟨[],_,rfl,.nil⟩
  | @next a part suffix rhs left right ih =>
    rw [interior] at ok
    split at ok
    · simp [marked right] at ok
    obtain ⟨⟨neutrality,effect⟩,good⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨xs,t,eq,w⟩ := ih more good
    have tested : check .paren [a] 0 0 := by simp [check,neutrality,beq_iff_eq.mp effect]
    exact ⟨part ++ xs,t,by simp [eq],(walk left (by simpa using syn) tested).append w⟩

private theorem peel {w : List Nat} {rhs : List Atom} (notClose : w ≠ [41])
    (hit : EndsHere c env rest (.word w :: rhs) ts) :
    ∃ t tail, ts = t::tail ∧ t.text.map Fin.val=w ∧ EndsHere c env rest rhs tail := by
  cases hit with
  | stop => contradiction
  | next left right =>
    obtain ⟨x,eq,word⟩ := Notation.word_iff.mp left
    have eq' := List.append_cancel_right (show _ = [x] ++ _ from eq)
    exact ⟨x,_,by rw [eq'];rfl,word,right⟩

private theorem afterOpen (hit : EndsHere c env rest rhs ts) (syn : rhs.all syntaxAtoms = true)
    (ok : shape rhs = true) (pre : Stream) (key : keyword pre.reverse = true) :
    possible (pre ++ ts) = true := by
  unfold shape at ok
  split at ok
  · obtain ⟨l,_,rfl,left,sub⟩ := peel (by decide) hit
    obtain ⟨inner,r,rfl,w⟩ := inside sub (Bool.and_eq_true_iff.mp syn).2 ok
    simp only [possible,List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
      List.nil_append,List.cons_append,List.tail_cons]
    rw [rewind w,scan]
    simp [left,key]
  · contradiction

theorem possible_of_guarded (hit : EndsHere c env rest rhs ts)
    (syn : rhs.all syntaxAtoms = true) (ok : guarded rhs = true) :
    possible ts = true := by
  unfold guarded at ok
  split at ok
  · obtain ⟨yes,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨k,_,rfl,name,rest⟩ := peel (by intro h; rw [h] at yes; contradiction) hit
    obtain ⟨a,_,rfl,await_,sub⟩ := peel (by decide) rest
    exact afterOpen sub (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syn).2).2 good [k,a]
      (by simp [keyword,await_,name,yes])
  · obtain ⟨yes,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨k,_,rfl,name,sub⟩ := peel (by intro h; rw [h] at yes; contradiction) hit
    exact afterOpen sub (Bool.and_eq_true_iff.mp syn).2 good [k] (by simp [keyword,name,yes])
  · contradiction

end Ecma262.Grammar.ASI.Control
