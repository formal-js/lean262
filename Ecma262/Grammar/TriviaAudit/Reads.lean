module

public import Ecma262.Grammar.LexicalDeterminism.Trivia
public import Ecma262.Grammar.FormatControls.Lexer

@[expose] public section

namespace Ecma262.Grammar.TriviaAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {c : Config} {g : Goal} {src chunk rest tail : Source} {p : CodePoint}
  {nt : NT} {a : Atom} {body : List Atom}

def Reads (c : Config) (body : List Atom) (src rest : Source) :=
  Derives c (fun _ => false) body (input src) (input rest)

theorem suffix (h : Reads c body src rest) : ∃ chunk, src = chunk ++ rest := by
  obtain ⟨d⟩ := h
  obtain ⟨_,eq⟩ := d.suffix
  obtain ⟨part,other,parts,_,same⟩ := List.map_eq_append_iff.mp eq
  exact ⟨_,by rw [parts,Notation.input_inj (a := other) same]⟩

theorem seq (a : Atom) : Reads c (a :: body) src rest ↔
    ∃ mid, Reads c [a] src mid ∧ Reads c body mid rest := by
  unfold Reads
  rw [Chart.Body.cons_iff a]
  constructor
  · rintro ⟨mid,⟨d⟩,later⟩
    obtain ⟨_,eq⟩ := d.suffix
    obtain ⟨_,other,_,_,same⟩ := List.map_eq_append_iff.mp eq
    exact ⟨other,by rw [show input other = mid from same];exact ⟨d⟩,
      by rw [show input other = mid from same];exact later⟩
  · rintro ⟨_,first,later⟩; exact ⟨_,first,later⟩

theorem optional : Reads c [.opt a] src rest ↔ src = rest ∨ Reads c [a] src rest := by
  constructor
  · rintro ⟨d⟩
    generalize eq : input src = ts at d
    cases d with
    | take next => exact .inr (by unfold Reads;rw [eq];exact ⟨next⟩)
    | skip next => cases next; exact .inl (Notation.input_inj eq)
  · rintro (rfl|d)
    · exact ⟨.skip .done⟩
    · obtain ⟨d⟩ := d; exact ⟨.take d⟩

theorem fixed (literal : Source) :
    Reads c [.chars (literal.map Fin.val)] src rest ↔ src = literal ++ rest := by
  rw [Reads,Notation.chars_input]
  constructor
  · rintro ⟨ps,rfl,eq⟩
    rw [List.map_inj_right (fun _ _ h => Fin.ext h)] at eq
    exact congrArg (· ++ rest) eq
  · exact fun eq => ⟨_,eq,rfl⟩

theorem singleton (eq : productions c nt = [⟨[],body,.always⟩]) :
    lexical c nt src rest ↔ Reads c body src rest := by
  unfold lexical
  rw [Notation.alternative_iff,eq]
  constructor
  · rintro ⟨r,_,m,_,_,d,_⟩
    cases List.mem_singleton.mp m
    exact d
  · intro read
    obtain ⟨d⟩ := read; obtain ⟨part,h⟩ := d.suffix
    exact ⟨_,part,.head _,h,rfl,⟨d⟩,rfl⟩

theorem alternatives (eq : productions c nt = [⟨[],body,.always⟩,⟨[],other,.always⟩]) :
    lexical c nt src rest ↔ Reads c body src rest ∨ Reads c other src rest := by
  unfold lexical
  rw [Notation.alternative_iff,eq]
  constructor
  · rintro ⟨r,_,m,_,_,d,_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact .inl d
    · exact .inr d
  · rintro (read|read)
    · obtain ⟨d⟩ := read; obtain ⟨part,h⟩ := d.suffix
      exact ⟨_,part,.head _,h,rfl,⟨d⟩,rfl⟩
    · obtain ⟨d⟩ := read; obtain ⟨part,h⟩ := d.suffix
      exact ⟨_,part,.tail _ (.head _),h,rfl,⟨d⟩,rfl⟩

theorem exclude {words : List (List Nat)}
    (eq : productions c nt = [⟨[],[.call .SourceCharacter []],.exclude words⟩]) :
    lexical c nt src rest ↔ ∃ p, src = p :: rest ∧ [p.val] ∉ words := by
  unfold lexical
  rw [Notation.alternative_iff,eq]
  constructor
  · rintro ⟨r,part,m,h,_,read,check⟩
    cases List.mem_singleton.mp m
    have source : lexical c .SourceCharacter src rest := read
    obtain ⟨d⟩ := (singleton (body := [.char .any]) rfl).mp source
    generalize eq : input src = ts at d
    cases d with | @char _ _ _ _ _ p _ next =>
    cases next
    have same : src = p :: rest := Notation.input_inj eq
    subst src
    have short : part = input [p] := List.append_cancel_right h.symm
    subst part
    exact ⟨_,rfl,by simpa [Condition.holds,spelling,input] using check⟩
  · rintro ⟨p,rfl,good⟩
    have sub : lexical c .SourceCharacter (p::rest) rest :=
      (singleton (body := [.char .any]) rfl).mpr ⟨.char rfl .done⟩
    exact ⟨_,input [p],.head _,rfl,rfl,sub,by simpa [Condition.holds,spelling,input] using good⟩

end Ecma262.Grammar.TriviaAudit
