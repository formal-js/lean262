module

public import Ecma262.Runtime.ExpressionCoverage.Total.Site
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.SwitchNested.Syntax

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Total
open Grammar FunctionLists Flow
open StatementAudit.Bindings (Retained Row)
open Exceptions (blockTest finallyTest catchTest lists armLists blockLists)
open SwitchNested (attempt acceptedCatch)

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {ctx : Context} {c : Config} {x y : Node} {l : Labels.Context}
  {ts us vs ws : Grammar.Stream} {ρ σ τ : Env} {xs ys zs : List Node}

private abbrev args : List Argument := [.pass .Yield,.pass .Await,.pass .Return]

private theorem block (p : Retained c .Block (.production .Block ts ρ xs)) :
    blockTest true (.production .Block ts ρ xs) = true := by
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.word [123],.word [125]],
    [.word [123],.call .StatementList args,.word [125]]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | word _ next => cases next with
      | word _ last => cases last; simp [blockTest]
  · cases h with
    | word _ next => cases next with
      | call _ close => cases close with
        | word _ last => cases last; simp [blockTest]

private theorem finalArm (p : Retained c .Finally (.production .Finally ts ρ xs)) :
    finallyTest true (.production .Finally ts ρ xs) = true := by
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.word [102,105,110,97,108,108,121],.call .Block args]] at m
  cases List.mem_singleton.mp m
  cases h with
  | word _ next => cases next with
    | call b last => cases last; exact block b

private theorem withParameter {lp rp kw : Grammar.Stream} {allow : Bool}
    (p : Retained c .CatchParameter (.production .CatchParameter us σ ys))
    (b : Retained c .Block (.production .Block vs τ zs))
    (checked : StatementErrors.checkCatch allow
      (.production .Catch ts ρ [.terminal kw,.terminal lp,.production .CatchParameter us σ ys,
        .terminal rp,.production .Block vs τ zs]) = .ok ()) :
    acceptedCatch true (.production .Catch ts ρ [.terminal kw,.terminal lp,
      .production .CatchParameter us σ ys,.terminal rp,.production .Block vs τ zs]) = true := by
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.call .BindingIdentifier [.pass .Yield,.pass .Await]],
    [.call .BindingPattern [.pass .Yield,.pass .Await]]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | call _ last =>
      cases last
      cases allow
      · apply Bool.or_eq_true_iff.mpr
        left
        simp only [catchTest,checked,block b,Bool.and_true]
      · apply Bool.or_eq_true_iff.mpr
        right
        simp only [Exceptions.Annex.simple,checked,block b,Bool.and_true]
  · cases h with
    | @call cs _ _ _ a φ _ _ last =>
      cases last
      have normal : StatementErrors.checkCatch false
          (.production .Catch ts ρ [.terminal kw,.terminal lp,.production .CatchParameter us σ
            [.production .BindingPattern a φ cs],.terminal rp,.production .Block vs τ zs]) = .ok () := by
        cases allow <;> exact checked
      apply Bool.or_eq_true_iff.mpr
      left
      simp only [catchTest,normal,block b,Bool.and_true]

private theorem handler {allow : Bool} (p : Retained c .Catch (.production .Catch ts ρ xs))
    (checked : StatementErrors.checkCatch allow (.production .Catch ts ρ xs) = .ok ()) :
    acceptedCatch true (.production .Catch ts ρ xs) = true := by
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.word [99,97,116,99,104],.word [40],
      .call .CatchParameter [.pass .Yield,.pass .Await],.word [41],.call .Block args],
    [.word [99,97,116,99,104],.call .Block args]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · cases h with
    | word _ rest => cases rest with
      | word _ rest => cases rest with
        | call param rest => cases rest with
          | word _ rest => cases rest with
            | call b last => cases last; exact withParameter param b checked
  · cases h with
    | word _ rest => cases rest with
      | call b last =>
        cases last
        exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨block b,rfl⟩))


/-- Invert the three try rows of the grammar. The catch-variable option is
taken from the original accepted source. Only a direct BindingIdentifier
can use the additional Annex B branch, never a destructuring pattern. -/
theorem tryChecks (site : Nested.Site ctx (.production .Statement ts ρ
    [.production .TryStatement us σ ys])) :
    let x := Node.production .Statement ts ρ [.production .TryStatement us σ ys]
    Exceptions.Annex.testWith true x = true ∧ SwitchNested.attempt true x = true := by
  obtain ⟨_,p⟩ := generated (site.down (y := .production .TryStatement us σ ys) ⟨[0],rfl⟩)
  have localCatch : Exceptions.Annex.Checked ctx (.production .Statement ts ρ
      [.production .TryStatement us σ ys]) := site.cert.catches
  obtain ⟨r,m,h⟩ := row p rfl (by decide)
  change r ∈ [[.word [116,114,121],.call .Block args,.call .Catch args],
    [.word [116,114,121],.call .Block args,.call .Finally args],
    [.word [116,114,121],.call .Block args,.call .Catch args,.call .Finally args]] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · cases h with
    | word _ next => cases next with
      | call b next => cases next with
        | call c last =>
          cases last
          have pass := handler c (localCatch ⟨[0,2],rfl⟩)
          simp only [acceptedCatch,Bool.true_and] at pass
          simp only [Exceptions.Annex.testWith,Exceptions.testWith,Exceptions.Annex.extra,
            attempt,acceptedCatch,block b,Bool.true_and,pass,and_self]
  · cases h with
    | word _ next => cases next with
      | call b next => cases next with
        | call f last =>
          cases last
          simp only [Exceptions.Annex.testWith,Exceptions.testWith,Exceptions.Annex.extra,
            attempt,block b,finalArm f,Bool.true_and,Bool.or_false,and_self]
  · cases h with
    | word _ next => cases next with
      | call b next => cases next with
        | call c next => cases next with
          | call f last =>
            cases last
            have pass := handler c (localCatch ⟨[0,2],rfl⟩)
            simp only [acceptedCatch,Bool.true_and] at pass
            simp only [Exceptions.Annex.testWith,Exceptions.testWith,Exceptions.Annex.extra,
              attempt,acceptedCatch,block b,finalArm f,Bool.true_and,Bool.and_true,pass,and_self]

private theorem fromBlock (safe : Labels.inspect .nesting x l = false) (mem : y ∈ blockLists x) :
    Labels.inspect .nesting y l = false := by
  unfold blockLists at mem
  split at mem
  · cases List.mem_singleton.mp mem
    change (false || (Labels.inspect .nesting _ l || (false || false))) = false at safe
    simpa only [Bool.false_or,Bool.or_false] using safe
  · contradiction

private theorem fromArm (safe : Labels.inspect .nesting x l = false) (mem : y ∈ armLists x) :
    Labels.inspect .nesting y l = false := by
  unfold armLists at mem
  split at mem
  · change (false || (Labels.inspect .nesting _ l || false)) = false at safe
    exact fromBlock (by simpa only [Bool.false_or,Bool.or_false] using safe) mem
  · change (false || (Labels.inspect .nesting _ l || false)) = false at safe
    exact fromBlock (by simpa only [Bool.false_or,Bool.or_false] using safe) mem
  · change (false || (false || (false || (false || (Labels.inspect .nesting _ l || false))))) =
      false at safe
    exact fromBlock (by simpa only [Bool.false_or,Bool.or_false] using safe) mem
  · contradiction

/-- Protected statements and their handlers introduce neither a switch
nor an iteration. In particular a try nested in a loop retains its
iteration context throughout the catch and finally arms. -/
theorem tryList (safe : Labels.inspect .nesting x l = false) (mem : y ∈ lists x) :
    Labels.inspect .nesting y l = false := by
  unfold lists at mem
  split at mem
  · change ((false || (Labels.inspect .nesting _ l || (Labels.inspect .nesting _ l || false))) ||
      false) = false at safe
    simp only [Bool.or_false,Bool.false_or,Bool.or_eq_false_iff] at safe
    rcases List.mem_append.mp mem with b|a
    · exact fromBlock safe.1 b
    · exact fromArm safe.2 a
  · change ((false || (Labels.inspect .nesting _ l || (Labels.inspect .nesting _ l ||
      (Labels.inspect .nesting _ l || false)))) || false) = false at safe
    simp only [Bool.or_false,Bool.false_or,Bool.or_eq_false_iff] at safe
    rcases List.mem_append.mp mem with init|f
    · rcases List.mem_append.mp init with b|a
      · exact fromBlock safe.1 b
      · exact fromArm safe.2.1 a
    · exact fromArm safe.2.2 f
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.Total
