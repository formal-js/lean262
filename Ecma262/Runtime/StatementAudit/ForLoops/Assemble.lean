module

public import Ecma262.Runtime.StatementAudit.ForLoops.Checks

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

open Declarations

def initialized : Slot → Bool
  | .call nt => nt == .Initializer
  | _ => false

theorem annex {xs : List Node} (eq : xs.map position = ss.map some) :
    isAnnex xs = ss.any initialized := by
  induction xs generalizing ss with
  | nil => cases ss <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ss with
    | nil => contradiction
    | cons h ss =>
      obtain ⟨e,f⟩ := List.cons.inj eq
      have head : (x.symbol == some .Initializer) = initialized h := by
        cases x with
        | token => contradiction
        | terminal => cases Option.some.inj e;rfl
        | production nt t a ns =>
          cases Option.some.inj e
          change (some nt == some NT.Initializer) = initialized (ForOfAudit.role (.call nt))
          by_cases pat : nt = .AssignmentPattern
          · subst nt;rfl
          have role : ForOfAudit.role (.call nt) = .call nt := by
            unfold ForOfAudit.role;split <;> first | rfl | rename_i e;cases e;contradiction
          rw [role]
          rfl
      change (_ || isAnnex xs) = (_ || ss.any initialized)
      simp only [ih f,head]

def Supported (r : Realm) (opts : Options) (cfg : Config) (x : Node) (path : List Nat) :=
  ∃ part : ScriptBody, compile r opts x path cfg false = .ok (.body part) ∧
    (∃ vs, namesOnly x vs ∧ namesOf vs = .ok (part.variables.flatMap IR.VarDecl.names)) ∧
    part.lexical = [] ∧ part.freeBreak = false ∧ part.freeContinue = false ∧ part.usingDecl = false

theorem apply_supported (req : Request r n y s k) (kind : k ∈ varKinds)
    (result : Supported r opts cfg s.tree s.path) : Local r opts cfg y s := by
  obtain ⟨part,done,⟨_,sc,ns⟩,l,b,c,u⟩ := result
  exact req.of_vars kind sc part done ns l b c u

theorem Items.word (h : Items r opts cfg legacy (.word w :: ss) xs ps) :
    ∃ t ys qs, xs = .terminal t :: ys ∧ ps = .word w :: qs ∧ spelling t = w ∧
      Items r opts cfg legacy ss ys qs := by
  cases h with
  | cons head tail => cases head with
    | word eq => exact ⟨_,_,_,rfl,rfl,eq,tail⟩

theorem Items.body (h : Items r opts cfg legacy [.call .Statement] xs ps) :
    ∃ t e ns part, xs = [.production .Statement t e ns] ∧ ps = [.body part] ∧
      varDeclaredNames (.production .Statement t e ns) =
        .ok ((bodyVars legacy part).flatMap IR.VarDecl.names) := by
  cases h with
  | cons head tail =>
    cases tail
    cases head with
    | body eq => exact ⟨_,_,_,_,rfl,rfl,eq⟩

theorem Items.expr (h : Items r opts cfg legacy (.call .Expression :: ss) xs ps) :
    ∃ t e ns z ys qs, xs = .production .Expression t e ns :: ys ∧ ps = .expr z :: qs ∧
      Items r opts cfg legacy ss ys qs := by
  cases h with
  | cons head tail => cases head;exact ⟨_,_,_,_,_,_,rfl,rfl,tail⟩

theorem Items.rhs (h : Items r opts cfg legacy (.call .AssignmentExpression :: ss) xs ps) :
    ∃ t e ns z ys qs, xs = .production .AssignmentExpression t e ns :: ys ∧ ps = .expr z :: qs ∧
      Items r opts cfg legacy ss ys qs := by
  cases h with
  | cons head tail => cases head;exact ⟨_,_,_,_,_,_,rfl,rfl,tail⟩

end Ecma262.Runtime.StatementAudit.ForLoops
