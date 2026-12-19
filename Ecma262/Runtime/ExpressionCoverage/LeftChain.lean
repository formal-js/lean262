module

public import Ecma262.Runtime.ExpressionCoverage.LeftCompiler

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Left
open Grammar ASI ScriptSyntax LoopAudit SourceAgreement.Localization Layouts
open StatementAudit.Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k j : NT} {x y : Node} {xs : List Node}
    {ts us w : Stream} {ρ σ : Env} {path : List Nat} {tail : Bool}

/-- Both grammar productions containing a tagged template are forbidden
before evaluation. The remaining eight alternatives are handled by
the compiler's actual indexed and tail-sensitive fold. -/
theorem chain {x : Node} (p : Input ctx .OptionalChain x) (ready : ChainReady ctx x)
    (path : List Nat) (tail : Bool) : ChainCode ctx x path tail := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  obtain ⟨row,m,h⟩ := grammar p (by decide)
  change row ∈ [_,_,_,_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases h
    rename_i question h
    cases h
    rename_i gen h
    cases h
    have arg := inputChild p (by decide) (by simp) gen
    obtain ⟨_,done⟩ := ready.arguments _ .here _ (by simp [Node.children]) arg (1::path)
    exact assemble p (.word question (.call done .done)) .start .args rfl tail
  · cases h
    rename_i question h
    cases h
    rename_i left h
    cases h
    rename_i gen h
    cases h
    rename_i right h
    cases h
    have key := inputChild p (by decide) (by simp) gen
    obtain ⟨_,done,_⟩ := ready.expression _ .here _ (by simp [Node.children]) key (2::path) false
    exact assemble p (.word question (.word left (.call done (.word right .done)))) .start .computed rfl tail
  · cases h
    rename_i question h
    cases h
    rename_i h
    cases h
    obtain ⟨_,done⟩ := publicName
      (validChild p (by decide) (List.mem_cons_of_mem _ List.mem_cons_self)) (1::path) false
    exact assemble p (.word question (.call done .done)) .start .publicStart rfl tail
  · cases h
    rename_i question h
    cases h
    rename_i gen h
    cases h
    have impossible := local_valid p (by decide)
    change false = true at impossible
    contradiction
  · cases h
    rename_i question h
    cases h
    rename_i h
    cases h
    obtain ⟨_,done⟩ := privateName
      (validChild p (by decide) (List.mem_cons_of_mem _ List.mem_cons_self)) (1::path) false
    exact assemble p (.word question (.call done .done)) .start .privateStart rfl tail
  · cases h
    rename_i before h
    cases h
    rename_i gen h
    cases h
    have prev := inputChild p (by decide) (by simp) before
    obtain ⟨_,_,init⟩ := chain prev ready.prior (0::path) false
    have arg := inputChild p (by decide) (by simp) gen
    obtain ⟨_,done⟩ := ready.arguments _ .here _ (by simp [Node.children]) arg (1::path)
    exact assemble p (.call init (.call done .done)) .more .args rfl tail
  · cases h
    rename_i before h
    cases h
    rename_i left h
    cases h
    rename_i gen h
    cases h
    rename_i right h
    cases h
    have prev := inputChild p (by decide) (by simp) before
    obtain ⟨_,_,init⟩ := chain prev ready.prior (0::path) false
    have key := inputChild p (by decide) (by simp) gen
    obtain ⟨_,done,_⟩ := ready.expression _ .here _ (by simp [Node.children]) key (2::path) false
    exact assemble p (.call init (.word left (.call done (.word right .done)))) .more .computed rfl tail
  · cases h
    rename_i before h
    cases h
    rename_i dot h
    cases h
    rename_i h
    cases h
    have prev := inputChild p (by decide) (by simp) before
    obtain ⟨_,_,init⟩ := chain prev ready.prior (0::path) false
    obtain ⟨_,done⟩ := publicName
      (validChild p (by decide) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (2::path) false
    exact assemble p (.call init (.word dot (.call done .done))) .more .publicMore rfl tail
  · cases h
    rename_i before h
    cases h
    rename_i gen h
    cases h
    have impossible := local_valid p (by decide)
    change false = true at impossible
    contradiction
  · cases h
    rename_i before h
    cases h
    rename_i dot h
    cases h
    rename_i h
    cases h
    have prev := inputChild p (by decide) (by simp) before
    obtain ⟨_,_,init⟩ := chain prev ready.prior (0::path) false
    obtain ⟨_,done⟩ := privateName
      (validChild p (by decide) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (2::path) false
    exact assemble p (.call init (.word dot (.call done .done))) .more .privateMore rfl tail
termination_by sizeOf x
decreasing_by all_goals subst_vars; simp; omega

end Ecma262.Runtime.ExpressionCoverage.Left
