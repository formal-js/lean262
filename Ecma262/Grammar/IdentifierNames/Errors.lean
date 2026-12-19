module

public import Ecma262.Grammar.IdentifierNames.Decoding

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierNames
open LexicalAudit

/-- A decoded sequence must have one IdentifierStartChar followed by
zero or more IdentifierPartChar code points. Neither spelling nor
normalization enters this check. -/
def Allowed : Source → Prop
  | [] => False
  | p :: ps => identifierCharAllowed true p ∧ ∀ q ∈ ps, identifierCharAllowed false q

variable {c : Config} {n : Node} {ps qs : Source} {p : CodePoint}

theorem allowed_iff (c : Config) (ps : Source) :
    Allowed ps ↔ ∃ p tail, ps = p :: tail ∧ lexical c .IdentifierStartChar [p] [] ∧
      ∀ q ∈ tail, lexical c .IdentifierPartChar [q] [] := by
  cases ps with
  | nil => simp [Allowed]
  | cons p ps =>
    have first (x : CodePoint) : lexical c .IdentifierStartChar [x] [] ↔
        identifierCharAllowed true x := by simpa [charGoal] using char_iff c true x [] []
    have next (x : CodePoint) : lexical c .IdentifierPartChar [x] [] ↔
        identifierCharAllowed false x := by simpa [charGoal] using char_iff c false x [] []
    simp only [first,next,Allowed]
    constructor
    · exact fun h => ⟨p,ps,rfl,h⟩
    · rintro ⟨_,_,eq,ok⟩
      cases eq
      exact ok

theorem Decodes.nonempty (d : Decodes c n ps) : ps ≠ [] := by
  cases d <;> simp

theorem allowed_append (ne : ps ≠ []) : Allowed (ps ++ [p]) ↔
    Allowed ps ∧ identifierCharAllowed false p := by
  cases ps with
  | nil => contradiction
  | cons q qs =>
    simp only [Allowed,List.cons_append,List.mem_append,List.mem_singleton]
    grind

theorem Letter.unique (a : Letter c start text p) (b : Letter c' start' text q) : p = q :=
  Option.some.inj (a.point.symm.trans b.point)

theorem Decodes.unique (a : Decodes c n ps) (b : Decodes c' n qs) : ps = qs := by
  induction a generalizing qs with
  | first one =>
    cases b with
    | first two => rw [one.unique two]
  | more _ one ih =>
    cases b with
    | more prior two => rw [one.unique two,ih prior]

private def guarded (start : Bool) (text : List Nat) : Option Source := do
  let p ← identifierCodePoint text
  guard (identifierCharAllowed start p)
  return [p]

private theorem guarded_iff (d : Letter c start text p) (qs : Source) :
    guarded start text = some qs ↔ qs = [p] ∧ identifierCharAllowed start p := by
  unfold guarded
  rw [d.point]
  cases h : identifierCharAllowed start p <;> simp [h,guard]
  · exact nofun
  · exact eq_comm

private theorem concatenate (x y : Option Source) (qs : Source) :
    (do return (← [x,y].mapM id).flatten : Option Source) = some qs ↔
      ∃ a b, x = some a ∧ y = some b ∧ qs = a ++ b := by
  cases x <;> cases y <;> simp [eq_comm]

/-- The library's guarded fold fails exactly for an early error on the
decoded points. In particular the syntax of a well-formed escape alone
does not establish that it can occupy a given position. -/
theorem Decodes.result (d : Decodes c n ps) (qs : Source) :
    identifierCodePoints n = some qs ↔ qs = ps ∧ Allowed ps := by
  induction d generalizing qs with
  | @first ts p _ _ _ _ one =>
    change (do return (← [guarded true (spelling ts)].mapM id).flatten : Option Source) = some qs ↔ _
    have unit (v : Option Source) : (do return (← [v].mapM id).flatten : Option Source) = v := by
      cases v <;> simp
    rw [unit,guarded_iff one]
    simp [Allowed]
  | @more n ps ts p _ _ _ _ prior one ih =>
    change (do return (← [identifierCodePoints n,guarded false (spelling ts)].mapM id).flatten :
      Option Source) = some qs ↔ _
    rw [concatenate,allowed_append prior.nonempty]
    simp only [ih,guarded_iff one]
    constructor
    · rintro ⟨a,b,⟨rfl,allowed⟩,⟨rfl,part⟩,rfl⟩
      exact ⟨rfl,allowed,part⟩
    · rintro ⟨rfl,allowed,part⟩
      exact ⟨_,_,⟨rfl,allowed⟩,⟨rfl,part⟩,rfl⟩

theorem Decodes.error (d : Decodes c n ps) : identifierCodePoints n = none ↔ ¬ Allowed ps := by
  cases h : identifierCodePoints n with
  | none =>
    have bad : ¬ Allowed ps := fun ok => by
      have good := (d.result ps).mpr ⟨rfl,ok⟩
      rw [h] at good
      contradiction
    exact iff_of_true rfl bad
  | some qs => simp [((d.result qs).mp h).2]

theorem token_points (t : Token) (n : Node) :
    identifierCodePoints (.token .IdentifierName t [n]) = identifierCodePoints n := by
  change (do return (← [identifierCodePoints n].mapM id).flatten : Option Source) = _
  cases identifierCodePoints n <;> simp

theorem name_iff (d : Parse c .IdentifierName [] (input xs)) (ps : Source) :
    identifierCodePoints (root d) = some ps ↔ Decodes c (root d) ps ∧ Allowed ps := by
  obtain ⟨qs,dec⟩ := decoded d
  rw [dec.result]
  constructor
  · rintro ⟨rfl,ok⟩
    exact ⟨dec,ok⟩
  · rintro ⟨other,ok⟩
    exact ⟨other.unique dec,dec.unique other ▸ ok⟩

end Ecma262.Grammar.IdentifierNames
