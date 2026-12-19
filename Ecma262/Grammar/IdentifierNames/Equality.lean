module

public import Ecma262.Grammar.IdentifierNames.Errors

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierNames
open UTF16

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Exclude the surrogate interval using the actual generated ID_Start
and ID_Continue tables. This matters for UTF-16 injectivity because
adjacent surrogate code points need not round-trip through UTF-16. -/
private def disjoint (blocks : List (List (Nat × Nat))) : Bool :=
  blocks.all fun block => block.all fun (a,b) => decide (b < 55296 ∨ 57344 ≤ a)

private theorem scalar_table (blocks : List (List (Nat × Nat))) {n : Nat}
    (ok : (blocks.any fun block => block.any fun (a,b) => decide (a ≤ n ∧ n ≤ b)) = true)
    (safe : disjoint blocks = true) : n < 55296 ∨ 57344 ≤ n := by
  obtain ⟨block,part,yes⟩ := List.any_eq_true.mp ok
  obtain ⟨⟨a,b⟩,member,inside⟩ := List.any_eq_true.mp yes
  have checked := List.all_eq_true.mp (List.all_eq_true.mp safe _ part) _ member
  simp only [decide_eq_true_eq] at checked inside
  omega

theorem scalar_allowed {p : CodePoint} (ok : identifierCharAllowed start p) :
    p.val < 55296 ∨ 57344 ≤ p.val := by
  have fst (a : ID_Start p.val) : p.val < 55296 ∨ 57344 ≤ p.val := by
    unfold ID_Start at a
    exact scalar_table _ a (by decide +kernel)
  have snd (a : ID_Continue p.val) : p.val < 55296 ∨ 57344 ≤ p.val := by
    unfold ID_Continue at a
    exact scalar_table _ a (by decide +kernel)
  cases start <;> simp [identifierCharAllowed] at ok <;> grind

theorem Allowed.scalar (ok : Allowed ps) (p : CodePoint) (mem : p ∈ ps) :
    p.val < 55296 ∨ 57344 ≤ p.val := by
  cases ps with
  | nil => cases mem
  | cons first rest =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact scalar_allowed ok.1
    · exact scalar_allowed (ok.2 _ tail)

private theorem recover (ps : Source) (safe : ∀ p ∈ ps, p.val < 55296 ∨ 57344 ≤ p.val) :
    (scan (ps.flatMap encode)).map Read.point = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have one := safe _ (.head _)
    have rest := ih (fun q m => safe q (.tail _ m))
    rw [List.flatMap_cons,encode]
    split
    · rename_i small
      let u : Unit16 := ⟨p.val,small⟩
      have notLead : ¬lead u := by unfold lead u; dsimp; omega
      change (scan (u :: ps.flatMap encode)).map Read.point = _
      generalize eq : ps.flatMap encode = tail at rest ⊢
      cases tail with
      | nil => rw [← rest]; rfl
      | cons v more =>
        rw [scan,dite_eq_right (fun h => notLead h.1),List.map_cons,rest]
        rfl
    · rename_i large
      let u : Unit16 := ⟨55296 + (p.val - 65536) / 1024,by omega⟩
      let v : Unit16 := ⟨56320 + (p.val - 65536) % 1024,by omega⟩
      have valid : lead u ∧ trail v := by unfold lead trail u v; dsimp; omega
      have eq : pair u v valid = p := by
        apply Fin.ext
        unfold pair u v
        dsimp
        omega
      change (scan (u :: v :: ps.flatMap encode)).map Read.point = _
      rw [scan,dite_eq_left valid,List.map_cons,rest]
      exact congrArg (· :: ps) eq

theorem Allowed.roundtrip (ok : Allowed ps) :
    (scan (ps.flatMap encode)).map Read.point = ps := recover ps ok.scalar

theorem same_units (left : Allowed ps) (right : Allowed qs) :
    ps.flatMap encode = qs.flatMap encode ↔ ps = qs := by
  refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
  exact left.roundtrip.symm.trans ((congrArg (fun us => (scan us).map Read.point) eq).trans
    right.roundtrip)

theorem string_iff {n : Node} {s : JSString} (ok : identifierCodePoints n = some ps) :
    identifierStringValue n = some s ↔ s.val = ps.flatMap encode := by
  rw [identifierStringValue,ok]
  change fromUnits (ps.flatMap encode) = some s ↔ _
  unfold fromUnits
  split
  · rw [Option.some.injEq,Subtype.ext_iff]
    exact eq_comm
  · rename_i large
    have ne : s.val ≠ ps.flatMap encode := fun eq => large (eq ▸ s.property)
    simp [ne]

/-- String equality for two representable IdentifierNames is precisely
pointwise equality after replacement of escapes, without normalization.
Code-point equality and same_units also apply to arbitrarily long names. -/
theorem same_string {c c' : Config} {s t : JSString}
    (d : Parse c .IdentifierName [] (input xs)) (e : Parse c' .IdentifierName [] (input ys))
    (a : identifierCodePoints (root d) = some ps) (b : identifierCodePoints (root e) = some qs)
    (x : identifierStringValue (root d) = some s) (y : identifierStringValue (root e) = some t) :
    s = t ↔ ps = qs := by
  rw [Subtype.ext_iff,(string_iff a).mp x,(string_iff b).mp y]
  exact same_units ((name_iff d _).mp a).2 ((name_iff e _).mp b).2

end Ecma262.Grammar.IdentifierNames
