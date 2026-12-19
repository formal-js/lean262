module

public import Ecma262.RegExp.Reader.Escape.LeadingCount

@[expose] public section

namespace Ecma262.RegExp.Reader.Leading.Inverse
open Grammar PatternGrammar Respell
open Respell.AnnexMixed
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A raw derivation and its exact syntax forest. We can forget priority
when proving that every possible successful tree compiles. -/
def Hit (body : List Atom) (src rest : Grammar.Stream) (children : List Node) :=
  ∃ d : Chart.D grammar env body src rest, d.forest = children

variable {ts rest : Grammar.Stream} {body : List Atom} {children : List Node}
    {nt : NT} {args : List Argument} {p : CodePoint} {r : Rule}

theorem Hit.raw (h : Hit body ts rest children) : Derives grammar env body ts rest := by
  obtain ⟨d,_⟩ := h;exact ⟨d⟩

theorem Hit.split {a : Atom} (h : Hit (a :: body) ts rest children)
    (simple : ∀ b, a ≠ .opt b := by intro _ eq; cases eq) :
    ∃ mid left right, Hit [a] ts mid left ∧ Hit body mid rest right ∧ children = left ++ right := by
  obtain ⟨d,rfl⟩ := h
  cases d with
  | chars proof next => exact ⟨_,_,_,⟨.chars proof .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | word proof next => exact ⟨_,_,_,⟨.word proof .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | char proof next => exact ⟨_,_,_,⟨.char proof .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | look proof next => exact ⟨_,_,_,⟨.look proof .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | noLT proof next => exact ⟨_,_,_,⟨.noLT proof .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | call mem on sub check next =>
    exact ⟨_,_,_,⟨.call mem on sub check .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | token sub next => exact ⟨_,_,_,⟨.token sub .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | skip next => exact ⟨_,_,_,⟨.skip .done,rfl⟩,⟨next,rfl⟩,rfl⟩
  | take sub => exact (simple _ rfl).elim

theorem Hit.call (h : Hit [.call nt args] ts rest children) (off : inactive args) :
    ∃ r ∈ productions grammar nt, ∃ part ns, ts = part ++ rest ∧
      matchesRule grammar (productions grammar) env ts r ∧ Hit r.rhs ts rest ns ∧
      children = [Node.production nt part env ns] ∧
      r.check.holds grammar (spelling part) = true ∧ (∀ p b, (p,b) ∈ r.conditions → env p = b) := by
  obtain ⟨d,rfl⟩ := h
  cases d with
  | call mem on sub check next =>
    cases next
    simp only [Derivation.forest]
    have transport {e : Env} (eq : e = env) {rhs part} (sub : Chart.D grammar e rhs (part ++ rest) rest) :
        Hit rhs (part ++ rest) rest sub.forest := by cases eq;exact ⟨_,rfl⟩
    have read := transport (binding off) sub
    rw [binding off] at on
    exact ⟨_,mem,_,_,rfl,⟨on,_,_,rfl,check,read.raw⟩,read,by simp [binding off],check,on⟩

theorem Hit.symbol {ps : Source} (h : Hit [.chars (ps.map Fin.val)] ts rest children) :
    ts = input ps ++ rest ∧ children = [.terminal (input ps)] := by
  obtain ⟨d,rfl⟩ := h
  cases d with
  | chars proof next =>
    cases next
    simp only [Derivation.forest]
    rw [(List.map_inj_right (fun _ _ => Fin.ext)).mp proof];exact ⟨rfl,rfl⟩

theorem Hit.look {b a} (h : Hit [.look b a] ts rest children) :
    ts = rest ∧ children = [] ∧ a.any (fun x => ahead x ts) = b := by
  obtain ⟨d,rfl⟩ := h
  cases d with
  | look proof next => cases next;exact ⟨rfl,rfl,proof⟩

theorem Hit.char (h : Hit [.chars [n]] (input [p]) [] children) :
    p.val = n ∧ children = [.terminal (input [p])] := by
  obtain ⟨d,rfl⟩ := h
  generalize eq : input [p] = src at d
  cases d with
  | chars proof next =>
    cases next
    rw [List.append_nil] at eq
    have same := Notation.input_inj eq
    cases same
    exact ⟨(List.cons.inj proof).1,rfl⟩

theorem Hit.last (h : Hit body (input [p]) rest children)
    (safe : body.all (Chart.LexicalTotal.Rank.allowed false))
    (ne : body.all Chart.LexicalTotal.Rank.emptyAtom = false) : rest = [] := by
  have small := shorter safe ne h.raw
  rw [show (input [p]).length = 1 from rfl] at small
  exact List.length_eq_zero_iff.mp (by omega)

theorem Hit.notTwo {a : Atom} (h : Hit (a :: body) (input [p]) rest children)
    (sa : Chart.LexicalTotal.Rank.allowed false a)
    (na : Chart.LexicalTotal.Rank.emptyAtom a = false)
    (safe : body.all (Chart.LexicalTotal.Rank.allowed false))
    (ne : body.all Chart.LexicalTotal.Rank.emptyAtom = false) : False := by
  obtain ⟨_,_,_,first,second,_⟩ := h.split (by rintro _ rfl;contradiction)
  cases first.last (by simp [sa]) (by simp [na])
  exact Nat.not_lt_zero _ (shorter safe ne second.raw)

end Ecma262.RegExp.Reader.Leading.Inverse
