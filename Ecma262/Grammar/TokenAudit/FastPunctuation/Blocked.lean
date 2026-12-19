module

public import Ecma262.Grammar.TokenAudit.FastPunctuation.Closure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TokenAudit.FastPunctuation
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem split_input {ps src : Source} {ts : Stream}
    (eq : input ps ++ ts = input src) : src = ps ++ ts.flatMap Token.text := by
  simpa [input,List.flatMap_map,Function.comp_def] using congrArg (List.flatMap Token.text) eq.symm

variable {c : Config} {g : Goal} {p : CodePoint} {tail rest : Source}

theorem impossible (guard : Safe g p tail) (d : Derivation c (productions c) env body ts rem) :
    blocked g body → ts = input (p :: tail) → False := by
  induction d with
  | chars eq next _ =>
    intro block h
    subst_vars
    rename_i ps _
    cases ps with
    | nil => contradiction
    | cons q qs =>
      obtain rfl : q = p := by simpa [input] using congrArg (fun t : Token => t.text) (List.cons.inj h).1
      simp only [blocked, List.map_cons, ban,Bool.or_eq_true_iff,Bool.and_eq_true,
        List.contains_iff_mem,beq_iff_eq, Bool.not_eq_true'] at block
      rcases block with (((bad|bad)|⟨a,b⟩)|⟨a,b⟩)|⟨a,b⟩
      · have mem := List.contains_iff_mem.mpr guard.first
        exact Bool.false_ne_true (bad.symm.trans mem)
      · exact Bool.false_ne_true ((guard.clean _ bad).symm.trans (begins.mpr ⟨_,_,split_input h,rfl⟩))
      · exact Bool.false_ne_true (b.symm.trans (guard.slash a))
      · exact Bool.false_ne_true (b.symm.trans (guard.curly a))
      · obtain ⟨a₁,a'⟩ := List.cons.inj a
        obtain rfl := List.map_eq_nil_iff.mp a'
        exact Bool.false_ne_true ((guard.point a₁).symm.trans (digits next b (List.cons.inj h).2))
  | char ok _ _ =>
    intro block h
    cases h
    have no := List.all_eq_true.mp (excludes_class block) _ guard.first
    have fix : (Fin.ofNat _ p.val : CodePoint) = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
    simp [fix,ok] at no
  | call rule _ _ _ _ ih _ =>
    intro block h
    have mem := List.contains_iff_mem.mp (show (excluded g).contains _ = true from block)
    exact ih (List.all_eq_true.mp (List.all_eq_true.mp (closure c g) _ mem) _ rule) h
  | skip _ ih =>
    intro block
    rename_i a _
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp block).2
  | take _ ih =>
    intro block
    rename_i a
    cases a <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp block).1
  | _ => intro block; contradiction

end Ecma262.Grammar.TokenAudit.FastPunctuation
