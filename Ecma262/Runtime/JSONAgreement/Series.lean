module

public import Ecma262.Runtime.JSONAgreement.Atoms

@[expose] public section

namespace Ecma262.Runtime.JSONAgreement.Series
open Grammar SourceAgreement.Localization

def entry (obj : Bool) : NT := if obj then .PropertyDefinition else .AssignmentExpression
def environment (obj : Bool) : Env := if obj then clear else inner
def list (obj : Bool) : NT := if obj then .PropertyDefinitionList else .ElementList
def close (obj : Bool) : List Nat := if obj then [125] else [93]

/-- An item may not start with a comma, spread, or either closing
delimiter. In particular the optional Elision before an array element
can never consume input at an item start. -/
def Begin (src : Stream) := ∃ t tail, src = t :: tail ∧ t.text.map Fin.val ≠ [44] ∧
    t.text.map Fin.val ≠ [46,46,46] ∧ t.text.map Fin.val ≠ [93] ∧ t.text.map Fin.val ≠ [125]

structure Item (obj : Bool) (part rest : Stream) : Prop where
  begin : Begin (part ++ rest)
  stops : Stops (entry obj) (part ++ rest) rest
  unique : Determined (entry obj) (environment obj) part rest

/-- The certified decomposition of the ECMA-404 list. Each item sees
the next delimiter and all the remaining tokens. -/
inductive Expected (obj : Bool) (stop : Stream) : Stream → Prop where
  | last (item : Item obj part stop) : Expected obj stop (part ++ stop)
  | more (item : Item obj part (t :: rest)) (comma : t.text.map Fin.val = [44])
      (next : Expected obj stop rest) : Expected obj stop (part ++ t :: rest)

variable {obj exactTree : Bool} {src part start rest stop tail last : Stream}
    {t : Token} {x y : Node} {xs ys : List Node}

theorem Expected.begins (p : Expected obj stop src) : Begin src := by
  cases p <;> exact Item.begin (by assumption)

theorem Expected.prepend {a b : Stream}
    (before : Expected obj (t :: b) a) (comma : t.text.map Fin.val = [44])
    (after : Expected obj stop b) : Expected obj stop a := by
  induction before with
  | last unit => exact .more unit comma after
  | more unit mark _ ih => exact .more unit mark ih

/-- A candidate item from an actual ECMAScript list derivation.
When proving stopping positions the environment and refinement are
arbitrary. When comparing trees, both are supplied by the enclosing
literal. Spread and elision candidates are ruled out by the first token. -/
def Candidate (obj exactTree : Bool) (src tail : Stream) (out : List Node) : Prop :=
  ¬Begin src ∨ ∃ part env kids x,
    part ++ tail = src ∧ Licensed {} (entry obj) env part tail kids ∧
    (exactTree = true → env = environment obj ∧ out = [x] ∧
      FullyRefines {} (.production (entry obj) part env kids) x)

theorem Item.endAt (h : Item obj part rest)
    (p : Candidate obj exactTree (part ++ rest) tail xs) : tail = rest := by
  obtain ⟨_,_,_,_,eq,d,_⟩ := p.resolve_left (fun bad => bad h.begin)
  exact h.stops d eq

theorem Item.same (h : Item obj part rest)
    (p : Candidate obj true (part ++ rest) rest xs)
    (q : Candidate obj true (part ++ rest) rest ys) : xs = ys := by
  obtain ⟨_,_,_,_,a,d,ok⟩ := p.resolve_left (fun bad => bad h.begin)
  obtain ⟨_,_,_,_,b,e,ok'⟩ := q.resolve_left (fun bad => bad h.begin)
  cases List.append_cancel_right a
  cases List.append_cancel_right b
  obtain ⟨rfl,rfl,first⟩ := ok rfl
  obtain ⟨rfl,rfl,second⟩ := ok' rfl
  rw [h.unique d e first second]

def branch (obj : Bool) (total tail : Stream) (children : List Node) : Node :=
  .production (list obj) (total.take (total.length - tail.length)) clear children

/-- A derivation of ElementList or PropertyDefinitionList read left to
right. The accumulator keeps the exact left-recursive production tree. -/
inductive Journey (obj exactTree : Bool) (total : Stream) :
    Stream → List Node → Stream → List Node → Prop
  | last {src rest : Stream} {xs acc : List Node} (item : Candidate obj exactTree src rest xs) :
      Journey obj exactTree total src acc rest (acc ++ xs)
  | more {src rest tail : Stream} {xs ys acc : List Node} {t : Token} (item : Candidate obj exactTree src (t :: tail) xs)
      (comma : t.text.map Fin.val = [44])
      (next : Journey obj exactTree total tail
        [branch obj total (t :: tail) (acc ++ xs),.terminal [t]] rest ys) :
      Journey obj exactTree total src acc rest ys

variable {total : Stream} {acc : List Node}

theorem Journey.add (path : Journey obj exactTree total src acc (t :: tail) xs)
    (comma : t.text.map Fin.val = [44]) (more : Candidate obj exactTree tail rest ys) :
    Journey obj exactTree total src acc rest
      ([branch obj total (t :: tail) xs,.terminal [t]] ++ ys) := by
  generalize eq : t :: tail = rem at path
  induction path with
  | last unit => cases eq; exact .more unit comma (.last more)
  | more unit mark _ ih => exact .more unit mark (ih eq)

def Closing (obj : Bool) (stop : Stream) := ∃ t tail, stop = t :: tail ∧ t.text.map Fin.val = close obj

theorem Closing.notComma (endAt : Closing obj (t :: rest)) : t.text.map Fin.val ≠ [44] := by
  obtain ⟨_,_,eq,mark⟩ := endAt
  cases eq
  rw [mark]
  cases obj <;> decide +kernel

inductive Boundary (obj : Bool) (stop : Stream) : Stream → Prop where
  | done : Boundary obj stop stop
  | next {t : Token} {tail : Stream} (comma : t.text.map Fin.val = [44]) (more : Expected obj stop tail) :
      Boundary obj stop (t :: tail)

theorem Expected.boundary (parts : Expected obj stop src) (endAt : Closing obj stop)
    (path : Journey obj exactTree total src acc rest xs) : Boundary obj stop rest := by
  induction parts generalizing acc with
  | last unit =>
    cases path with
    | last p => cases unit.endAt p; exact .done
    | more p mark _ =>
      cases unit.endAt p
      exact (endAt.notComma mark).elim
  | more unit mark next ih =>
    cases path with
    | last p => rw [unit.endAt p]; exact .next mark next
    | more p _ later =>
      cases unit.endAt p
      exact ih later

theorem Expected.same (parts : Expected obj stop src) (endAt : Closing obj stop)
    (p : Journey obj true total src acc stop xs)
    (q : Journey obj true total src acc stop ys) : xs = ys := by
  induction parts generalizing acc xs ys with
  | last unit =>
    cases p with
    | more a mark _ => cases unit.endAt a; exact (endAt.notComma mark).elim
    | last a =>
      cases q with
      | more b mark _ => cases unit.endAt b; exact (endAt.notComma mark).elim
      | last b => rw [unit.same a b]
  | more unit _ _ ih =>
    cases p with
    | last a => cases unit.endAt a; exact (endAt.notComma (by assumption)).elim
    | more a _ later =>
      cases unit.endAt a
      cases q with
      | last b => cases unit.endAt b; exact (endAt.notComma (by assumption)).elim
      | more b _ last =>
        cases unit.endAt b
        rw [unit.same a b] at later
        exact ih later last

end Ecma262.Runtime.JSONAgreement.Series
