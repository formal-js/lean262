module

public import Ecma262.Runtime.SourceAgreement.Static
public import Ecma262.Grammar.Chart.Total

@[expose] public section

namespace Ecma262.Runtime.SourceAgreement
open Grammar ASI SourceCode Chart Chart.Total

/-- Complete list of fully refined and source-restored trees. Repeated
derivations may give the same tree. The enumeration makes no assumption
of syntactic unambiguity, including inside supplemental grammars. -/
abbrev Trees (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  {xs : List Node // ∀ t, t ∈ xs ↔ RefinedText c goal args src t}

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

def fromPrimary (syn : LexicalAudit.syntactic goal = true)
    (p : Primary c goal args src) (fuel : Nat := 200000) : Trees c goal args src :=
  let ps := totalParses c goal args p.data.tokens fuel
  let tests := totalTests c goal args fuel
  let under (q : Parse c goal args p.data.tokens) :=
    if @Decidable.decide _ (Chart.Total.allowed tests p.data.original p.data.marks q) then
      (totalRefinements c (root q) fuel).val.map (restoreSpans p.data.marks)
    else []
  ⟨ps.val.flatMap under, by
    obtain ⟨_,lex⟩ := p.data.lexed
    intro t
    rw [LexicalDeterminism.fixed_stream syn lex p.parse p.steps,List.mem_flatMap]
    constructor
    · rintro ⟨q,_,m⟩
      unfold under at m
      split at m
      · rename_i allowed
        obtain ⟨tree,mem,rfl⟩ := List.mem_map.mp m
        exact ⟨q,@of_decide_eq_true _ (Chart.Total.allowed tests p.data.original p.data.marks q) allowed,tree,(totalRefinements c (root q) fuel).property tree |>.mp mem,rfl⟩
      · contradiction
    · rintro ⟨q,steps,tree,ref,rfl⟩
      refine ⟨q,ps.property q,?_⟩
      unfold under
      have yes := @decide_eq_true _ (Chart.Total.allowed tests p.data.original p.data.marks q) steps
      rw [ite_eq_left yes]
      exact List.mem_map_of_mem (((totalRefinements c (root q) fuel).property tree).mpr ref)⟩

def trees (c : Config) (goal : NT) (args : List Argument) (syn : LexicalAudit.syntactic goal = true)
    (src : Source) (fuel : Nat := 200000) : Trees c goal args src :=
  match primary c goal args syn src fuel with
  | .error failure => ⟨[],by
      intro t
      exact ⟨fun impossible => False.elim (by cases impossible),
        fun ok => False.elim (ok.derivation.excludes_failure failure.down)⟩⟩
  | .ok p => fromPrimary syn p fuel

def alternatives (entry : Entry) (f : Features) (src : Source) (fuel := 200000) :=
  trees (entry.config f) entry.goal [] (by cases entry <;> rfl) src fuel

end Ecma262.Runtime.SourceAgreement
