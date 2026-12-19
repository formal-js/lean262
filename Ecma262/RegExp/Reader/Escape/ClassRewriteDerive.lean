module

public import Ecma262.RegExp.Reader.Escape.ClassRewriteOne

@[expose] public section

namespace Ecma262.RegExp.Reader.ClassRewrite
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite UnicodeDisplay EscapedRewrite NestedRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node} {c : Config}
    {n : Nat} {ts us rest part : Grammar.Stream} {xs ys cs ds : List Node}
    {body : List Atom} {args : List Argument}

open EscapedRewrite.Classes

theorem prepend (a : DerivesAt k n ρ [.call nt args] ts part [x])
    (b : DerivesAt k n ρ body part rest ys) :
    DerivesAt k n ρ (.call nt args :: body) ts rest (x :: ys) := by
  obtain ⟨d,p,f⟩ := a
  obtain ⟨e,q,g⟩ := b
  cases d with
  | call mem on sub check next =>
    cases next
    simp only [Derivation.forest,List.cons.injEq] at f
    refine ⟨.call mem on sub check e,⟨p.1,p.2.1,q⟩,?_⟩
    rw [Derivation.forest,g,f.1]

/-- Reconstruct every production with its actual following tokens.
This includes lookahead after && and both characters of a reserved
double punctuator, and priority for existing Unicode escapes. -/
theorem derive (u : k.unicode = true)
    (d : Chart.D (cfgN k n) ρ body ts rest)
    (ok : body.all (enabled (ρ .UnicodeMode)) = true) (law : recursivelyOrdered d)
    (delta : Delta rest us) : Reclass k n ρ body ts d.forest us := by
  induction d generalizing us with
  | done => exact ⟨[],[],fun s _ can => ⟨s,List.contains_iff_mem.mp can,.nil _⟩,delta,
      ⟨.done,trivial,rfl⟩,.nil⟩
  | @chars txt _ _ tail _ ps h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨out,ys,move,step,⟨t,o,f⟩,row⟩ := ih ok.2 law delta
    refine ⟨input ps ++ out,_,?_,?_,?_,.chars row⟩
    · intro s dest can
      obtain ⟨first,after⟩ := Bool.and_eq_true_iff.mp can
      obtain ⟨last,mem,more⟩ := move _ _ after
      refine ⟨last,mem,Moves.prefix ?_ more⟩
      rw [Node.span,Notation.spelling_input,h];exact ⟨first,rfl⟩
    · rw [List.append_assoc]; exact step.left _
    · rw [List.append_assoc];exact ⟨.chars h t,o,congrArg (List.cons _) f⟩
  | look h _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨out,ys,move,step,⟨t,o,f⟩,row⟩ := ih ok.2 law delta
    exact ⟨out,_,fun s dest can => move s dest can,step,
      ⟨.look ((step.look ok.1).symm.trans h) t,o,f⟩,.look row⟩
  | @skip _ _ _ _ a _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨out,ys,move,step,⟨t,o,f⟩,row⟩ := ih ok.2 law delta
    refine ⟨out,_,?_,step,⟨.skip t,o,f⟩,.skip row⟩
    intro s dest can
    cases a <;> try contradiction
    exact move _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp can).1).1
  | @take e a _ _ _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have yes := ok.1
    have ok' : enabled (e .UnicodeMode) a = true := by cases a <;> first | exact yes | contradiction
    obtain ⟨out,ys,move,step,⟨t,o,f⟩,row⟩ := ih
      (by rw [List.all_cons,Bool.and_eq_true];exact ⟨ok',ok.2⟩) law delta
    refine ⟨out,_,?_,step,⟨.take t,o,f⟩,.take row⟩
    intro s dest can
    cases a <;> try contradiction
    obtain ⟨pair,last⟩ := Bool.and_eq_true_iff.mp can
    exact move _ _ (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp pair).2,last⟩)
  | @call nt rule ρ args part tail _ _ mem on sub check next left right =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨prior,inside,later⟩ := law
    obtain ⟨out,ys,move,step,after,row⟩ := right ok.2 later delta
    have yes := called (c := cfgN k n) ok.1
    have single : One k n ρ nt args part sub.forest tail (out ++ us) := by
      by_cases act : structural nt = true
      · have main := mem
        rw [main_rules (c := cfgN k n) k.main (known yes)] at main
        exact one_branch act mem on yes (List.append_cancel_right sub.forest_span)
          (left (branch act main yes).1 inside step)
      exact one_leaf u mem sub (.call (part := part) (ts := tail) mem on sub check .done)
        ⟨prior,inside,trivial⟩ rfl yes act step
    obtain ⟨front,ds,across,both,read,eq⟩ := single
    rw [Derivation.forest]
    refine ⟨front ++ out,_,Tracks.call across move,?_,?_,.call eq row⟩
    · rw [List.append_assoc];exact both
    · rw [List.append_assoc];exact prepend read after
  | _ => rw [List.all_cons,Bool.and_eq_true] at ok;have bad := ok.1;contradiction

theorem character (u : k.unicode = true)
    (d : Chart.D (cfgN k n) (bindArgs (cfgN k n) k.env Context.pass) classBody (part ++ ts) ts)
    (law : recursivelyOrdered d) (delta : Delta ts us) :
    ∃ out ys, Moves .outside part out .outside ∧
      DerivesAt k n (bindArgs (cfgN k n) k.env Context.pass) classBody (out ++ us) us ys ∧
      Edit (.production .Atom part (bindArgs (cfgN k n) k.env Context.pass) d.forest)
        (.production .Atom out (bindArgs (cfgN k n) k.env Context.pass) ys) := by
  obtain ⟨out,ys,track,_,read,row⟩ := derive u d (by rw [head_mode k u n];rfl) law delta
  rw [List.append_cancel_right d.forest_span] at track
  obtain ⟨last,mem,move⟩ := track .outside [.outside] rfl
  cases List.mem_singleton.mp mem
  refine ⟨out,ys,move,read,?_⟩
  generalize d.forest = cs at row ⊢
  cases row with | call h tail => cases tail; exact h.obs _ _ _

end Ecma262.RegExp.Reader.ClassRewrite
