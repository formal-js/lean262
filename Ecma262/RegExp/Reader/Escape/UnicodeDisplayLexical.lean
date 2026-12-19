module

public import Ecma262.RegExp.Reader.Escape.UnicodeDisplayClosed

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeDisplay
open Grammar Respell.Printable
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Line terminators are forbidden even inside a class and immediately
after a backslash. A slash is a delimiter only outside both contexts. -/
def allowed (s : State) (n : Nat) : Bool :=
  ![10,13,8232,8233].contains n &&
  (n != 47 || decide (s ≠ .first ∧ s ≠ .outside))

def good : State → List Nat → Bool
  | _,[] => true
  | s,n :: ns => allowed s n && good (advance s n) ns

/-- Check only delimiters and nonemptiness. On the main Pattern grammar
the final-state check follows from the grammar, independently of flags. -/
def visible (xs : Source) : Bool := !xs.isEmpty && good .first (xs.map Fin.val)

private def Start (xs : Source) := xs = [] ∨ Body xs

private inductive Built : State → Source → Prop
  | first : Built .first []
  | outside {xs} (done : Body xs) : Built .outside xs
  | escaped {xs} (base : Start xs) : Built .escaped (xs ++ [92])
  | inside {xs ys} (base : Start xs) (seq : Sequence ClassPiece ys) :
      Built .inside (xs ++ 91 :: ys)
  | classEscaped {xs ys} (base : Start xs) (seq : Sequence ClassPiece ys) :
      Built .classEscaped (xs ++ 91 :: (ys ++ [92]))
  | bad {xs} : Built .badStart xs

private theorem add {xs chunk : Source} (base : Body xs) (h : Piece false chunk) :
    Body (xs ++ chunk) := by
  obtain ⟨p,ps,rfl,first,seq⟩ := base
  exact ⟨p,ps ++ chunk,List.append_assoc ..,first,.snoc seq h⟩

private theorem finish {xs chunk : Source} (base : Start xs) (h : ∀ b, Piece b chunk) :
    Built .outside (xs ++ chunk) := by
  rcases base with rfl|body
  · exact .outside ⟨chunk,[],(List.append_nil _).symm,h _,.nil⟩
  exact .outside (add body (h _))

private theorem step {s : State} {xs : Source} (built : Built s xs) (p : CodePoint)
    (ok : allowed s p.val) : Built (advance s p.val) (xs ++ [p]) := by
  have nt : NonTerminator p := by
    simpa [NonTerminator] using (Bool.and_eq_true_iff.mp ok).1
  cases built with
  | bad => exact .bad
  | escaped base =>
    rw [List.append_assoc]
    exact finish base (fun _ => .escaped p nt)
  | classEscaped base seq =>
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact .inside base (.snoc seq (.escaped p nt))
  | inside base seq =>
    by_cases esc : p.val = 92
    · have eq : p = 92 := Fin.ext esc
      subst p
      simp only [List.append_assoc,List.cons_append]
      exact .classEscaped base seq
    by_cases stop : p.val = 93
    · have eq : p = 93 := Fin.ext stop
      subst p
      simp only [List.append_assoc,List.cons_append]
      exact finish base (fun _ => .bracket seq)
    rw [show advance .inside p.val = .inside by simp [advance]]
    simp only [List.append_assoc,List.cons_append]
    exact .inside base (.snoc seq (.plain p nt (by simp [stop,esc])))
  | first =>
    by_cases star : p.val = 42
    · rw [star];exact .bad
    by_cases esc : p.val = 92
    · have eq : p = 92 := Fin.ext esc
      subst p
      exact .escaped (.inl rfl)
    by_cases start : p.val = 91
    · have eq : p = 91 := Fin.ext start
      subst p
      exact .inside (.inl rfl) .nil
    rw [show advance .first p.val = .outside by simp [advance]]
    have slash : p.val ≠ 47 := by simpa using (Bool.and_eq_true_iff.mp ok).2
    exact .outside ⟨[p],[],rfl,.plain p nt (by simp [start,esc,slash]) (fun _ => star),.nil⟩
  | outside body =>
    by_cases esc : p.val = 92
    · have eq : p = 92 := Fin.ext esc
      subst p
      exact .escaped (.inr body)
    by_cases start : p.val = 91
    · have eq : p = 91 := Fin.ext start
      subst p
      exact .inside (.inr body) .nil
    rw [show advance .outside p.val = .outside by simp [advance]]
    have slash : p.val ≠ 47 := by simpa using (Bool.and_eq_true_iff.mp ok).2
    exact .outside (add body (.plain p nt (by simp [start,esc,slash]) (by simp)))

private theorem read {s : State} {pre xs : Source}
    (built : Built s pre) (ok : good s (xs.map Fin.val)) :
    Built (walk s (xs.map Fin.val)) (pre ++ xs) := by
  induction xs generalizing s pre with
  | nil => simpa [walk] using built
  | cons p xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simpa only [List.append_assoc,List.cons_append,List.nil_append,walk,List.map_cons,List.foldl_cons] using ih (step built p a) b

theorem printable {xs : Source} (complete : Closed xs) (ok : visible xs) : Body xs := by
  obtain ⟨ne,passed⟩ := Bool.and_eq_true_iff.mp ok
  have done : Built (walk .first (xs.map Fin.val)) xs := read .first passed
  rcases List.mem_cons.mp complete with first|end'
  · rw [first] at done
    cases done; contradiction
  rw [List.mem_singleton.mp end'] at done
  cases done with | outside h => exact h

theorem no_delimiters {xs : Source} (ne : xs ≠ [])
    (safe : ∀ p ∈ xs, p.val ∉ [47,10,13,8232,8233]) : visible xs := by
  refine Bool.and_eq_true_iff.mpr ⟨by simpa using ne,?_⟩
  suffices all : ∀ s, good s (xs.map Fin.val) = true from all _
  clear ne
  induction xs with
  | nil => intro s; rfl
  | cons p ps ih =>
    intro s
    have h := safe p (.head _)
    simp at h
    exact Bool.and_eq_true_iff.mpr ⟨by simp [allowed,h],ih (fun q m => safe q (.tail _ m)) _⟩

theorem good_append (s : State) (xs ys : List Nat) :
    good s (xs ++ ys) = (good s xs && good (walk s xs) ys) := by
  induction xs generalizing s with
  | nil => simp [good,walk]
  | cons n ns ih => simp only [List.cons_append,good,ih,Bool.and_assoc,walk,List.foldl_cons]

def Valid (s : State) (xs : List Nat) (t : State) := good s xs = true ∧ walk s xs = t

theorem Valid.append {s t u : State} {xs ys : List Nat} (x : Valid s xs t) (y : Valid t ys u) :
    Valid s (xs ++ ys) u := by
  rw [Valid,good_append,UnicodeDisplay.append,x.2,x.1]
  exact y

end Ecma262.RegExp.Reader.UnicodeDisplay
