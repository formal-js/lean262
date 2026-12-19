module

public import Ecma262.RegExp.Reader.Escape.UnicodeRewriteEarly

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.UnicodeRewrite
open Grammar PatternGrammar Respell Respell.Mixed
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {k : Context} {x x' y : Node} {e : Env} {ts us : Grammar.Stream}

theorem parallel {P Q : Shape → Prop} {a : Option (Subtype P)} {b : Option (Subtype Q)}
    (ok : a.map Subtype.val = b.map Subtype.val) :
    (a = none ∧ b = none) ∨
      ∃ s, ∃ (p : P s) (q : Q s), a = some ⟨s,p⟩ ∧ b = some ⟨s,q⟩ := by
  cases a with
  | none => cases b <;> simp_all
  | some left =>
    cases b with
    | none => contradiction
    | some right =>
      obtain ⟨a,p⟩ := left
      obtain ⟨b,q⟩ := right
      have eq : a = b := Option.some.inj ok
      subst b
      exact .inr ⟨_,p,q,rfl,rfl⟩

/-- The unchanged right subtree is compiled at the same absolute
path in each tree. Recurse through the actual shape computation,
including named indices, captures and quantifier bases. -/
theorem Rewrite.suffix_shape (h : Rewrite k x x') (node : Node) (path : List Nat) :
    (describe (branch ts e x y) k.annex node (0 :: 2 :: path)).map Subtype.val =
    (describe (branch us e x' y) k.annex node (0 :: 2 :: path)).map Subtype.val := by
  induction node,path using describe.induct
  case case34 => rw [describe,describe] <;> first | rfl | assumption
  all_goals
    conv => lhs; rw [describe]
    conv => rhs; rw [describe]
  all_goals first | rfl | skip
  all_goals try simp only [List.cons_append,before h.old,before h.new,h.indices (ts := ts) (us := us)]
  all_goals first | rfl | skip
  all_goals
    first
    | (rename_i ih₁ ih₂
       rcases parallel ih₁ with ⟨l,r⟩|⟨_,_,_,l,r⟩ <;>
         rcases parallel ih₂ with ⟨a,b⟩|⟨_,_,_,a,b⟩ <;>
         rw [l,r,a,b] <;> rfl)
    | (rename_i ih
       rcases parallel ih with ⟨l,r⟩|⟨_,_,_,l,r⟩ <;> rw [l,r] <;> rfl)

end Ecma262.RegExp.Reader.UnicodeRewrite
