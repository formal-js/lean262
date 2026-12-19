module

public import Ecma262.Grammar.ASI.Prefix
public import Ecma262.Grammar.Notation.Terminals

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.ASI.Restricted
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def awaitWord : List Nat := [97,119,97,105,116]

def keyword (text : List Nat) : Bool :=
  [[97,115,121,110,99], [98,114,101,97,107], [99,111,110,116,105,110,117,101],
   [114,101,116,117,114,110], [116,104,114,111,119], [117,115,105,110,103],
   [121,105,101,108,100], awaitWord].contains text

def punct (text : List Nat) : Bool :=
  [[43,43],[45,45],[61,62]].contains text

def signal : Atom → Bool
  | .word w => keyword w
  | .call nt _ => nt == .CoverAwaitExpressionAndAwaitUsingDeclarationHead
  | _ => false

def protectedGap (lead : Bool) : Atom → List Atom → Bool
  | .noLT,.word w :: _ => lead || punct w
  | .noLT,_ :: _ => lead
  | _,_ => true

def guarded : Bool → List Atom → Bool
  | _,[] => true
  | lead,a :: tail => protectedGap lead a tail && guarded (signal a) tail

/-- Each restricted gap in every generated production either follows
one of the listed keywords or the await cover, or precedes ++, -- or =>.
Lookahead atoms are independent, even those that mention no-LT. -/
theorem rules (c : Config) (nt : NT) :
    (productions c nt).all (fun r => guarded false r.rhs) := by
  cases nt <;> first | rfl | (rcases c with ⟨_|_,_|_,_|_,_|_,_,_⟩ <;> rfl)

def warning (before : Stream) : Bool :=
  before.any (fun t => t.text.map Fin.val == awaitWord) ||
  before.getLast?.any (fun t => keyword (t.text.map Fin.val))

def possible (before : Stream) (t : Token) : Bool := warning before || punct (t.text.map Fin.val)

variable {c : Config} {a : Atom} {env : Env} {part rest before : Stream} {t : Token}

theorem consumed (past : Derives c env [a] (part ++ rest) rest) (trigger : signal a) :
    warning part := by
  cases a <;> try contradiction
  case word w =>
    obtain ⟨u,eq,hit⟩ := Notation.word_iff.mp past
    have one : part = [u] := List.append_cancel_right eq
    simp [one,warning,hit,show keyword w = true from trigger]
  case call nt args =>
    have eq : nt = .CoverAwaitExpressionAndAwaitUsingDeclarationHead := beq_iff_eq.mp trigger
    subst nt
    obtain ⟨d⟩ := past
    generalize h : part ++ rest = ts at d
    cases d with
    | @call _ r _ _ chunk _ _ _ mem _ sub _ next =>
      cases next
      have one : part = chunk := List.append_cancel_right h
      subst part
      change r ∈ rulesCoverAwaitExpressionAndAwaitUsingDeclarationHead at mem
      obtain rfl := List.mem_singleton.mp mem
      generalize e : chunk ++ rest = xs at sub
      cases sub with
      | @word _ _ _ _ _ u hit next =>
        cases chunk with
        | nil =>
          obtain ⟨_,tail⟩ := next.suffix
          simp only [List.nil_append] at e
          have := congrArg List.length e
          rw [List.length_cons,tail,List.length_append] at this
          omega
        | cons v vs =>
          obtain rfl := (List.cons.inj e).1
          simp [warning,hit,awaitWord]

private theorem append (part : Stream) (warn : warning before) : warning (part ++ before) := by
  cases before with
  | nil => contradiction
  | cons hd tl =>
    simp only [warning,List.any_append,List.getLast?_append] at *
    simp at warn ⊢
    grind

private theorem terminal (a : Atom) (ok : protectedGap false .noLT (a :: body))
    (path : Reaches c t rest env parent [a] before role false kind) :
    punct (t.text.map Fin.val) := by
  cases a <;> try contradiction
  cases path with
  | word eq => rw [eq]; exact ok
  | prior past next => cases next

private theorem reached (path : Reaches c t rest env parent body before role gap kind)
    (ok : guarded lead body) (restricted : gap = true) :
    possible before t ∨ (lead = true ∧ before = []) := by
  induction path generalizing lead with
  | word | token => contradiction
  | @prior _ _ part suffix a _ _ _ _ past _ ih =>
    obtain ⟨_,tail⟩ := Bool.and_eq_true_iff.mp ok
    rcases ih tail restricted with yes|⟨trigger,rfl⟩
    · left
      rcases Bool.or_eq_true_iff.mp yes with h|h
      · exact Bool.or_eq_true_iff.mpr (.inl (append part h))
      · exact Bool.or_eq_true_iff.mpr (.inr h)
    · left
      exact Bool.or_eq_true_iff.mpr (.inl (by simpa using consumed past trigger))
  | @take _ _ a _ _ _ _ _ _ ih =>
    have safe : guarded false [a] := by cases a <;> rfl
    exact .inl ((ih safe restricted).resolve_right (by simp))
  | call mem _ _ _ ih =>
    exact .inl ((ih (List.all_eq_true.mp (rules c _) _ mem) restricted).resolve_right (by simp))
  | restricted head =>
    cases lead
    · exact .inl (Bool.or_eq_true_iff.mpr (.inr
        (terminal _ (Bool.and_eq_true_iff.mp ok).1 head)))
    · exact .inr ⟨rfl,rfl⟩

/-- This is a necessary condition for a restricted token, including in
the presence of arbitrary completed siblings and earlier insertions. -/
theorem necessary (hit : restrictedToken c goal args before t rest) :
    possible before t := by
  obtain ⟨_,_,path⟩ := hit
  exact (reached (lead := false) path rfl rfl).resolve_right (by simp)

end Ecma262.Grammar.ASI.Restricted
