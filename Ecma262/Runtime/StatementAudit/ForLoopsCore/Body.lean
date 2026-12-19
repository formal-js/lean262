module

public import Ecma262.Runtime.StatementAudit.ForLoopsCore.Binding

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar ASI ScriptSyntax SourceCode LoopAudit
open SourceAgreement.Localization Layouts
open ExpressionCoverage (Input Within core core_typed core_down core_solved valid_script)
open Bindings (Retained Row)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {k j nt : NT} {c cfg : Config}
    {path : List Nat} {n x y z : Node} {s : Site} {i : Nat} {legacy : Bool}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}


open Declarations
open ExpressionCoverage.Script (Supply)

/-- Simple statement bodies with unlabelled jumps. The outer Statement
and the two jump forms are checked separately from the loop's head. -/
def simpleBody (j : NT) (ys : List Node) :=
  simpleKinds.contains j ||
    ([NT.BreakStatement,.ContinueStatement].contains j && decide (ys.length = 2))

def bodyTest : Node → Bool
  | .production .Statement _ _ [.production j _ _ ys] => simpleBody j ys
  | .production .Statement .. => false
  | _ => true

private theorem bodyCall
    (p : Retained c .Statement (.production .Statement ts ρ [.production j us σ ys])) :
    Retained c j (.production j us σ ys) := by
  obtain ⟨_,_,row⟩ := projected p (by decide)
  cases row with | call sub => exact sub

private theorem supported (clean : Supply r opts n)
    (a : At r opts n path j (.production j us σ ys)) (kind : j ∈ simpleKinds) :
    ∃ act, Action r opts (config r (base r) n) path j ys act := by
  obtain ⟨row,m,fit⟩ := projected a.input.generated (by
    simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> decide)
  simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals cases List.mem_singleton.mp m
  · cases fit with
    | word _ tail => cases tail; exact ⟨_,.empty⟩
  · cases fit with
    | word _ tail =>
      cases tail with
      | word _ last => cases last;exact ⟨_,.debugger⟩
  · cases fit with
    | call sub tail =>
      cases tail with
      | word _ last =>
        cases last
        have operand := a.down (i := 0) (by decide) rfl sub
        obtain ⟨e,done,_⟩ := clean.typed operand.whereIs (by decide) (by decide)
          operand.input (0::path) false
        exact ⟨_,.expr done⟩
  · cases fit with
    | word _ tail =>
      cases tail with
      | call sub tail =>
        cases tail with
        | word _ last =>
          cases last
          have operand := a.down (i := 1) (by decide) rfl sub
          obtain ⟨e,done,_⟩ := clean.typed operand.whereIs (by decide) (by decide)
            operand.input (1::path) false
          exact ⟨_,.thrown done⟩

theorem bodyItem (clean : Supply r opts n)
    (a : At r opts n path .Statement (.production .Statement ts ρ xs))
    (test : bodyTest (.production .Statement ts ρ xs) = true) :
    Solved r opts n path legacy .Statement (.production .Statement ts ρ xs) := by
  unfold bodyTest at test
  split at test <;> try contradiction
  case h_3 => rename_i bad; exact (bad _ _ _ rfl).elim
  rename_i j us σ ys eq
  cases eq
  have sub := a.down (i := 0) (by decide) rfl (bodyCall a.input.generated)
  simp only [simpleBody,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at test
  rcases test with regular|⟨jump,len⟩
  · obtain ⟨act,action⟩ := supported clean sub regular
    refine ⟨.body (plain act),?_,.body ?_⟩
    · exact compileNodeOf (nt := .Statement) (by decide) (DeclarationAudit.children_cons
        (action.compiled (ts := us) (ρ := σ)) DeclarationAudit.children_nil)
    · cases legacy <;> cases action <;> rfl
  obtain ⟨row,m,fit⟩ := projected sub.input.generated (by rcases jump with rfl|rfl <;> decide)
  rcases jump with rfl|rfl
  all_goals
    change row ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
  all_goals
    cases fit
    rename_i tail
    cases tail
    rename_i last
    cases last
    try simp at len
    try (rename_i done; cases done; simp at len)
  · exact ⟨.body {code := .break none,freeBreak := true},rfl,.body (by cases legacy <;> rfl)⟩
  · exact ⟨.body {code := .continue none,freeContinue := true},rfl,.body (by cases legacy <;> rfl)⟩

end Ecma262.Runtime.StatementAudit.ForLoops
