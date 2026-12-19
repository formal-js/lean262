module

public import Ecma262.Grammar.TokenAudit.EscapedIdentifier.Width

@[expose] public section

namespace Ecma262.Grammar.TokenAudit.EscapedName
open LexicalAudit RawName
open TriviaAudit (Reads seq suffix)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Config} {g : Goal} {p q : CodePoint} {nt : NT}
  {src tail chunk rest : Source}

variable {i j : Nat}

/-- Structurally tail recursive. Only the certified width of an escape
introduces pending characters to be consumed. An invalid escape stops
the token before the backslash. -/
def loop : Source → Nat → Nat → Nat × Source
  | [],i,_ => (i,[])
  | _::tail,i,k+1 => loop tail (i+1) k
  | p::tail,i,0 =>
    match width false p tail with
    | some k => loop tail (i+1) k
    | none => (i,p::tail)

def start (p : CodePoint) (tail : Source) : Option (Nat × Source) :=
  (width true p tail).map (loop tail 1)

theorem consume (xs : Source) : loop (xs ++ src) i xs.length =
    loop src (i + xs.length) 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,loop.eq_def]
    dsimp only
    rw [ih,show i + 1 + xs.length = i + (xs.length + 1) by omega]

def Greedy (c : Config) (src rest : Source) : Prop :=
  Trail c src rest ∧ ∀ t, Trail c src t → rest.length ≤ t.length

theorem stopped (none : ∀ t, ¬lexical c .IdentifierPart src t) : Greedy c src src := by
  refine ⟨.stop,fun _ h => ?_⟩
  cases h with
  | stop => exact Nat.le_refl _
  | more one _ => exact (none _ one).elim

theorem advance (one : ∀ t, lexical c .IdentifierPart src t ↔ tail = t)
    (more : Greedy c tail rest) : Greedy c src rest := by
  refine ⟨.more ((one _).mpr rfl) more.1,fun t h => ?_⟩
  cases h with
  | stop =>
    exact Nat.le_trans (more.2 _ .stop) (Nat.le_of_lt (part_smaller ((one _).mpr rfl)))
  | more first later =>
    cases (one _).mp first
    exact more.2 _ later

theorem scanned (c : Config) {src : Source} {i : Nat} (eq : loop src i 0 = (j,rest)) :
    ∃ part : Source, src = part ++ rest ∧ j = i + part.length ∧ Greedy c src rest := by
  cases src with
  | nil =>
    cases eq
    exact ⟨[],rfl,rfl,stopped (fun _ h => Nat.not_lt_zero _ (part_smaller h))⟩
  | cons p tail =>
    rw [loop.eq_def] at eq
    dsimp only at eq
    split at eq
    · rename_i k size
      obtain ⟨front,later,rfl,rfl,read⟩ := width_exact size c
      rw [consume] at eq
      obtain ⟨part,parts,len,more⟩ := scanned c eq
      exact ⟨p::(front ++ part),by rw [parts]; simp,
        by simp only [List.length_append,List.length_cons]; omega,advance read more⟩
    · rename_i miss
      cases eq
      exact ⟨[],rfl,rfl,stopped (fun _ => width_absent miss)⟩
termination_by src.length
decreasing_by subst_vars; simp; omega

theorem started (c : Config) (eq : start p tail = some (j,rest)) :
    p::tail = (p::tail).take j ++ rest ∧ (p::tail).take j ≠ [] ∧
    lexical c .IdentifierName (p::tail) rest ∧
    ∀ t, lexical c .IdentifierName (p::tail) t → rest.length ≤ t.length := by
  obtain ⟨_,hit,read⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨part,later,rfl,rfl,first⟩ := width_exact hit c
  rw [consume] at read
  obtain ⟨more,parts,len,greedy⟩ := scanned c read
  have srcEq : p::(part ++ later) = (p::(part ++ more)) ++ rest := by rw [parts];simp
  have taken : (p::(part ++ later)).take j = p::(part ++ more) := by
    rw [srcEq,show j = (p::(part ++ more)).length from by simp; omega,List.take_left]
  refine ⟨by rw [taken]; exact srcEq,by rw [taken]; simp,
    greedy.1.attach (name_iff.mpr (.inl ((first _).mpr rfl))),fun t lex => ?_⟩
  obtain ⟨_,letter,trail⟩ := chain lex
  cases (first _).mp letter
  exact greedy.2 t trail

theorem present (h : lexical c .IdentifierName (p::tail) rest) :
    ∃ result, start p tail = some result := by
  obtain ⟨_,first,_⟩ := chain h
  obtain ⟨_,yes⟩ := width_present (b := true) first
  exact ⟨_,by rw [start,yes];rfl⟩

end Ecma262.Grammar.TokenAudit.EscapedName
