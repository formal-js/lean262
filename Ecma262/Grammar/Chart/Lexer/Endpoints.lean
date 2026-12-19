module

public import Ecma262.Grammar.Chart.Lexer.Coverage

@[expose] public section

namespace Ecma262.Grammar.Chart

def lexicalQuery (c : Config) (nt : NT) (src : Source) : Query :=
  ⟨nt,bindArgs c (fun _ => false) [],input src⟩

abbrev LexicalRows (c : Config) (nt : NT) (src : Source) :=
  { xs : List (Reply c (lexicalQuery c nt src)) // Covers c (lexicalQuery c nt src) xs }

variable {c : Config} {nt : NT} {src : Source} {g : Goal}

def Reply.recognized (a : Reply c (lexicalQuery c nt src)) :
    D c (fun _ => false) [.call nt []] (input src) a.rest :=
  a.prepend (args := []) .done

/-- Endpoints of lexical queries are again code-point inputs, because
the reply splits an input containing exactly one code point per token. -/
theorem Reply.remaining (a : Reply c (lexicalQuery c nt src)) :
    input (src.drop a.part.length) = a.rest := by
  have eq : input src = a.part ++ a.rest := a.split
  change List.map _ (src.drop _) = _
  rw [List.map_drop]
  change (input src).drop _ = _
  rw [eq,List.drop_left]

theorem Reply.recognized_drop (a : Reply c (lexicalQuery c nt src)) :
    lexical c nt src (src.drop a.part.length) := by
  unfold lexical
  rw [a.remaining]
  exact ⟨a.recognized⟩

theorem LexicalRows.endpoint (rows : LexicalRows c nt src) (rest : Source) :
    lexical c nt src rest ↔ ∃ a ∈ rows.val, a.rest = input rest := by
  constructor
  · rintro ⟨d⟩
    exact rows.property _ _ _ _ _ rfl d
  · rintro ⟨a,_,eq⟩
    unfold lexical
    rw [← eq]
    exact ⟨a.recognized⟩

def LexicalRows.matches (rows : LexicalRows c nt src) (rest : Source) :
    Decidable (lexical c nt src rest) :=
  let ts := input rest
  if ok : rows.val.any (fun a => decide (a.rest = ts)) then
    .isTrue ((rows.endpoint rest).mpr (by simpa [ts] using ok))
  else
    .isFalse (fun lex => ok (by simpa [ts] using (rows.endpoint rest).mp lex))

def LexicalRows.absent (rows : LexicalRows c nt src) :
    Decidable (∀ rest, ¬ lexical c nt src rest) :=
  match eq : rows.val with
  | [] => .isTrue (by
      intro rest lex
      have hit := (rows.endpoint rest).mp lex
      simp [eq] at hit)
  | a :: _ => .isFalse (fun no => no _ a.recognized_drop)

/-- Maximality is determined before the numeric-literal restriction.
An invalid continuation after a number cannot be repaired by choosing
a shorter input element. -/
structure Maximum (c : Config) (g : Goal) (src : Source) where
  chunk : Source
  rest : Source
  parts : src = chunk ++ rest
  recognized : lexical c g.nt src rest
  maximal : ∀ other, lexical c g.nt src other → rest.length ≤ other.length

theorem Maximum.unique (a : Maximum c g src) {chunk rest : Source}
    (b : Longest c g src chunk rest) : a.chunk = chunk ∧ a.rest = rest := by
  have k := Nat.le_antisymm (a.maximal _ b.recognized) (b.maximal _ a.recognized)
  have eq := a.parts.symm.trans b.parts
  have l := congrArg List.length eq
  simp only [List.length_append,k] at l
  have len : a.chunk.length = chunk.length := by omega
  have u := congrArg (List.take a.chunk.length) eq
  rw [List.take_left,len,List.take_left] at u
  subst chunk
  exact ⟨rfl,List.append_cancel_left eq⟩

def LexicalRows.maximum (rows : LexicalRows c g.nt src) (nonempty : rows.val ≠ []) :
    Maximum c g src :=
  let a := List.minOn (fun a => a.rest.length) rows.val nonempty
  { chunk := src.take a.part.length
    rest := src.drop a.part.length
    parts := (List.take_append_drop _ _).symm
    recognized := a.recognized_drop
    maximal := by
      intro other lex
      obtain ⟨b,mem,eq⟩ := (rows.endpoint other).mp lex
      have le : a.rest.length ≤ b.rest.length := List.apply_minOn_le_of_mem
        (f := fun x => x.rest.length) mem
      rw [eq,← a.remaining] at le
      simpa only [input,List.length_map] using le }

end Ecma262.Grammar.Chart
