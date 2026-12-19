module

public import Ecma262.Grammar.Notation.OneOf

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation.ContextFree

inductive Symbol (T N : Type) where
  | terminal (value : T)
  | nonterminal (name : N)

abbrev Form (T N : Type) := List (Symbol T N)
abbrev Grammar (T N : Type) := N → List (Form T N)

variable {T N : Type} {g : Grammar T N} {a b d : Form T N} {xs ys : List T}

def chain (rhs : Form T N) : Prop :=
  ∃ (left right : List T) (n : N), rhs = left.map .terminal ++ .nonterminal n :: right.map .terminal

def nonterminalCount (rhs : Form T N) : Nat :=
  (rhs.filterMap fun | .nonterminal n => some n | .terminal _ => none).length

private theorem count_prefix (xs : List T) (rhs : Form T N) :
    nonterminalCount (xs.map .terminal ++ rhs) = nonterminalCount rhs := by
  induction xs <;> simp_all [nonterminalCount]

private theorem count_zero (rhs : Form T N) (h : nonterminalCount rhs = 0) :
    ∃ xs : List T, rhs = xs.map .terminal := by
  induction rhs with
  | nil => exact ⟨[],rfl⟩
  | cons a rhs ih =>
    cases a with
    | terminal t =>
      obtain ⟨xs,rfl⟩ := ih h
      exact ⟨t :: xs,rfl⟩
    | nonterminal n => simp [nonterminalCount] at h

theorem chain_iff (rhs : Form T N) : chain rhs ↔ nonterminalCount rhs = 1 := by
  constructor
  · rintro ⟨left,right,n,rfl⟩
    rw [count_prefix]
    change nonterminalCount (N := N) (right.map .terminal) + 1 = 1
    have h := count_prefix right ([] : Form T N)
    rw [List.append_nil] at h
    rw [h]; rfl
  · induction rhs with
    | nil => intro h; contradiction
    | cons a rhs ih =>
      cases a with
      | terminal t =>
        intro h
        obtain ⟨left,right,n,rfl⟩ := ih h
        exact ⟨t :: left,right,n,rfl⟩
      | nonterminal n =>
        intro h
        change nonterminalCount rhs + 1 = 1 at h
        obtain ⟨xs,rfl⟩ := count_zero rhs (by omega)
        exact ⟨[],xs,n,rfl⟩

/-- Replace any occurrence in a sentential form, including occurrences
with unexpanded nonterminals on both sides. -/
inductive Rewrite (g : Grammar T N) : Form T N → Form T N → Prop
  | step (left right : Form T N) (rule : rhs ∈ g n) :
      Rewrite g (left ++ .nonterminal n :: right) (left ++ rhs ++ right)

inductive Many (g : Grammar T N) : Form T N → Form T N → Prop
  | refl {a : Form T N} : Many g a a
  | more {a b d : Form T N} (step : Rewrite g a b) (rest : Many g b d) : Many g a d

theorem Many.trans (h : Many g a b) (k : Many g b d) : Many g a d := by
  induction h with
  | refl => exact k
  | more step _ ih => exact .more step (ih k)

theorem Many.context (h : Many g a b) (left right : Form T N) :
    Many g (left ++ a ++ right) (left ++ b ++ right) := by
  induction h with
  | refl => exact .refl
  | more step _ ih =>
    apply Many.more _ ih
    cases step with
    | step l r rule => simpa using Rewrite.step (left ++ l) (r ++ right) rule

/-- A finite derivation by subtrees, each generating its own terminal
span in child order. -/
inductive Parsed (g : Grammar T N) : Form T N → List T → Prop
  | empty : Parsed g [] []
  | terminal (next : Parsed g rest ts) : Parsed g (.terminal t :: rest) (t :: ts)
  | node (rule : rhs ∈ g n) (children : Parsed g rhs part)
      (next : Parsed g rest ts) : Parsed g (.nonterminal n :: rest) (part ++ ts)

theorem Parsed.split (left right : Form T N)
    (h : Parsed g (left ++ right) xs) :
    ∃ first second, xs = first ++ second ∧ Parsed g left first ∧ Parsed g right second := by
  induction left generalizing xs with
  | nil => exact ⟨[],xs,rfl,.empty,h⟩
  | cons a left ih =>
    cases h with
    | @terminal _ _ t next =>
      obtain ⟨first,second,rfl,x,y⟩ := ih next
      exact ⟨t :: first,second,rfl,.terminal x,y⟩
    | @node _ _ part _ _ rule children next =>
      obtain ⟨first,second,rfl,x,y⟩ := ih next
      exact ⟨part ++ first,second,(List.append_assoc ..).symm,.node rule children x,y⟩

theorem Rewrite.backward (step : Rewrite g a b) (h : Parsed g b xs) : Parsed g a xs := by
  cases step with
  | @step n rhs left right rule =>
    rw [List.append_assoc] at h
    induction left generalizing xs with
    | nil =>
      obtain ⟨first,second,rfl,x,y⟩ := Parsed.split rhs right h
      exact .node rule x y
    | cons a left ih =>
      cases h with
      | terminal next => exact .terminal (ih next)
      | node other children next => exact .node other children (ih next)

theorem Parsed.generate (h : Parsed g a xs) : Many g a (xs.map .terminal) := by
  induction h with
  | empty => exact .refl
  | @terminal _ _ t _ ih => simpa using ih.context [.terminal t] []
  | @node n rhs part rest ts rule children next left right =>
    apply Many.more (.step [] rest rule)
    rw [List.map_append]
    exact (show Many g (rhs ++ rest) (part.map .terminal ++ rest) from
      left.context [] rest).trans (by simpa using right.context (part.map .terminal) [])

/-- The arbitrary replacement language of a goal symbol is precisely
the language generated by finite parse trees, also for left recursion,
empty productions, or a grammar with cycles. -/
theorem language_iff (g : Grammar T N) (a : Form T N) (xs : List T) :
    Many g a (xs.map .terminal) ↔ Parsed g a xs := by
  refine ⟨fun h => ?_,Parsed.generate⟩
  have parsed : Parsed g (xs.map .terminal) xs := by
    clear h
    induction xs with
    | nil => exact .empty
    | cons x xs ih => exact .terminal ih
  generalize eq : xs.map Symbol.terminal = target at h parsed
  clear eq
  induction h with
  | refl => exact parsed
  | more step _ ih => exact step.backward (ih parsed)



theorem terminals (g : Grammar T N) (xs ys : List T) :
    Parsed g (xs.map .terminal) ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .empty
  | cons x xs ih =>
    constructor
    · intro h; cases h with
      | terminal next => rw [(ih _).mp next]
    · rintro rfl; exact .terminal ((ih xs).mpr rfl)

theorem goal_of_words (words : List (List T)) (xs : List T) :
    Many (fun _ : Unit => words.map (fun w => w.map .terminal))
      [.nonterminal ()] (xs.map .terminal) ↔ xs ∈ words := by
  rw [language_iff]
  constructor
  · intro h
    cases h with
    | node rule children next =>
      cases next
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp rule
      rw [List.append_nil,← (terminals _ _ _).mp children]
      exact mem
  · intro mem
    rw [←List.append_nil xs] at *
    exact .node (List.mem_map.mpr ⟨xs,by simpa using mem,rfl⟩)
      ((terminals _ xs xs).mpr rfl) .empty

/-- In a code-point one-of production the abstract rewriting relation
and the generated grammar agree on every input, including a multi-point
punctuator. A complete parse consumes the entire input. -/
theorem generated_language {c : Config} {nt : NT} {words : List (List Nat)}
    (printed : OneOf nt .chars words) (ps : Source) :
    Many (fun _ : Unit => words.map (fun w => w.map .terminal))
        [.nonterminal ()] ((ps.map Fin.val).map .terminal) ↔
      lexical c nt ps [] := by
  rw [goal_of_words]
  simpa [lexical] using
    (finite_text (ρ := fun _ => false) (left := ps) (tail := [])
      (one_of_rules c printed)).symm

end Ecma262.Grammar.Notation.ContextFree
