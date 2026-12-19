module

public import Ecma262.Runtime.OptionalFeatures.Choice
public import Ecma262.Runtime.WithAudit

@[expose] public section

namespace Ecma262.Runtime.OptionalFeatures
open Conformance Grammar WithAudit
open LoopAudit (compile accepted)

variable {c : Config} {ts rest : Stream} {args : List Argument}

/-- The sole Legacy heading without the Normative Optional mark is
WithStatement. Introduce both grammar calls from the actual body, for
arbitrary flags and trailing input. Neither rule needs an Annex B guard. -/
def mandatory {ρ : Env}
    (body : Derivation c (productions c)
      (bindArgs c (bindArgs c ρ args) [.pass .Yield,.pass .Await,.pass .Return])
      [.word [119,105,116,104],.word [40],
       .call .Expression [.on .In,.pass .Yield,.pass .Await],.word [41],
       .call .Statement [.pass .Yield,.pass .Await,.pass .Return]]
      (ts ++ rest) rest) :
    Derivation c (productions c) ρ [.call .Statement args] (ts ++ rest) rest :=
  .call (part := ts) (ts := rest)
    (r := ⟨[],[.call .WithStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (by intro _ _ nil; cases nil)
    (.call (part := ts) (ts := rest) (r := ⟨[],_,.always⟩) (.head _)
      (by intro _ _ nil; cases nil) body rfl .done) rfl .done

/-- A single parse yields the same pair of local early-error tests in
every feature profile. Compilation in a legal context still requires
translations of both child expressions/statements. Resulting programs
have the draft's evaluation semantics for every returning frame. -/
theorem legacy (d : Parse c .WithStatement args ts) :
    ∃ f : Form c (bindArgs c (fun _ => false) args),
      root d = f.tree ts ∧
      ∀ (p : Profile) (cfg : Config) (path : List Nat) (tail : Bool),
        let forbidden := cfg.strict = true ∨ cfg.moduleGoal = true ∨ Chain f.stmt
        (accepted p.realm p.opts cfg (root d) = .error .syntaxError ↔ forbidden) ∧
        (forbidden → compile p.realm p.opts (root d) path cfg tail = .error .syntaxError) ∧
        ∀ (e : Syntax.Expr) (s : ScriptBody),
          compile p.realm p.opts f.expr (2 :: path) cfg false = .ok (.expr e) →
          compile p.realm p.opts f.stmt (4 :: path) cfg tail = .ok (.body s) →
          ¬forbidden →
          ∃ b : ScriptBody, compile p.realm p.opts (root d) path cfg tail = .ok (.body b) ∧
            ∀ (δ : Dispatch) h final out, ReturnsToFrame δ p.realm (e.eval p.realm) (s.run p.realm) h →
              (Runs δ h (b.run p.realm) final out ↔ EvaluationOf δ p.realm (e.eval p.realm) (s.run p.realm) h final out) := by
  obtain ⟨f,tree⟩ := shape d
  have chain : isLabelledFunction f.stmt = true ↔ Chain f.stmt := by
    unfold Form.stmt
    apply body_chain d
    rw [tree]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨f,tree,?_⟩
  intro p cfg path tail forbidden
  have test : prohibited cfg f.stmt = true ↔ forbidden := by
    simp only [prohibited,Bool.or_eq_true,chain,or_assoc,forbidden]
  rw [tree,local_check]
  refine ⟨?_,fun bad => rejected f (test.mpr bad),?_⟩
  · rw [←test]
    cases prohibited cfg f.stmt <;> simp
  · intro e s expr stmt legal
    refine ⟨assembled e s,?_,fun _ _ _ _ live => evaluation_iff live⟩
    rw [compiled f expr stmt,ite_eq_right (mt test.mp legal)]

end Ecma262.Runtime.OptionalFeatures
