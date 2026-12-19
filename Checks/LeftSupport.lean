import Ecma262.Runtime.ExpressionCoverage.Left
import Checks.AtomSupport
import Checks.CallAudit

namespace Checks.LeftSupport
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ExpressionCoverage
open ExpressionCoverage.Left
open Checks.AtomSupport (context valid input_of_parse)
open Checks.PatternAudit (thisT rhs spacedThis)
open Checks.ClassSyntax (MatchNT lp rp privateX)
open Checks.CallAudit (thisMember opt addCall optComputed)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def optPrivate : MatchNT .OptionalChain [opt,privateX] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [opt,privateX]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (.word rfl (.token ?_ .done)) rfl next
  firstRule (input privateX.text)
  refine .chars (ps := [35]) (ts := input [120]) rfl ?_
  exact Checks.ASI.SourceCheck.letter 120 rfl .done

def access {xs : Grammar.Stream} (chain : MatchNT .OptionalChain xs) :
    Parse {} .OptionalExpression [] (thisT::xs) := by
  unfold Parse
  rw [← List.append_nil (thisT :: xs)]
  firstRule (thisT::xs)
  refine thisMember (rest := xs ++ []) ?_
  exact chain (rest := []) .done

def member := access optPrivate
def call := access (addCall optPrivate)
def indexed := access (addCall optComputed)

def newT : Token := {text := [110,101,119]}

def constructThis : Parse {} .NewExpression [] [newT,spacedThis] := by
  refine Derivation.call (part := [newT,spacedThis]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  iterate 3 firstRule [spacedThis]
  exact .word (t := spacedThis) rfl .done

theorem construct (r : Realm) (strict : Bool) : Typed (context r strict) (root constructThis) := by
  have input : Input (context r strict) .NewExpression (root constructThis) :=
    input_of_parse (ctx := context r strict) constructThis [] (valid rfl (by cases strict <;> rfl))
  refine typed input (by decide) ⟨?_,?_⟩
  · intro y mem j _ p
    obtain ⟨_,_,_,rfl⟩ := p.shape
    change _ ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq
    intro path tail
    cases strict <;> cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
  · intro y mem p
    obtain ⟨_,_,_,rfl⟩ := p.shape
    change _ ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq <;> cases eq

theorem optional_input (r : Realm) (strict : Bool) :
    Typed (context r strict) (root member) ∧ Typed (context r strict) (root call) ∧
    Typed (context r strict) (root indexed) := by
  have one : Input (context r strict) .OptionalExpression (root member) :=
    input_of_parse (ctx := context r strict) member [] (valid rfl (by cases strict <;> rfl))
  have two : Input (context r strict) .OptionalExpression (root call) :=
    input_of_parse (ctx := context r strict) call [] (valid rfl (by cases strict <;> rfl))
  have three : Input (context r strict) .OptionalExpression (root indexed) :=
    input_of_parse (ctx := context r strict) indexed [] (valid rfl (by cases strict <;> rfl))
  refine ⟨typed one (by decide) ⟨?_,?_⟩, typed two (by decide) ⟨?_,?_⟩,
    typed three (by decide) ⟨?_,?_⟩⟩
  all_goals
    intro y mem
    change _ ∈ [_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    first
    | intro j kind p
      obtain ⟨_,_,_,rfl⟩ := p.shape
      rcases mem with eq|eq <;> cases eq
      · intro path tail
        cases strict <;> cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
      · contradiction
    | intro p
      obtain ⟨_,_,_,rfl⟩ := p.shape
      rcases mem with eq|eq <;> cases eq
      constructor <;> intro parent edge z site arg
      all_goals
        obtain ⟨_,_,_,rfl⟩ := arg.shape
        cases edge
        try case' prior edge => cases edge
  all_goals
    first | change _ ∈ [_,_] at site | change _ ∈ [_,_,_,_] at site
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    first | rcases site with eq|eq|eq|eq <;> cases eq | rcases site with eq|eq <;> cases eq
  all_goals
    first
    | intro path tail
      cases strict <;> cases tail <;> exact ⟨rhs,rfl,rfl,rfl,rfl⟩
    | intro path
      cases strict <;> exact ⟨[],rfl⟩

def lhs : Parse {} .LeftHandSideExpression [] [thisT,opt,privateX] :=
  Checks.CallAudit.optional thisMember optPrivate (rest := []) .done

theorem left_hand_side (r : Realm) (strict : Bool) :
    Typed (context r strict) (root lhs) := by
  have input : Input (context r strict) .LeftHandSideExpression (root lhs) :=
    input_of_parse (ctx := context r strict) lhs [] (valid rfl (by cases strict <;> rfl))
  refine typed input (by decide) ⟨?_,?_⟩
  · intro y mem _ _ _
    change _ ∈ [_] at mem
    rw [List.mem_singleton.mp mem]
    intro path tail
    cases strict <;> cases tail <;> exact ⟨{
      code := .optionalChain rhs.code (.privateName Checks.ClassSyntax.xName) []
      privateRef := true},rfl,rfl,rfl,rfl⟩
  · intro y mem p
    obtain ⟨_,_,_,rfl⟩ := p.shape
    change _ ∈ [_] at mem
    cases List.mem_singleton.mp mem

/-- A final private access and a subsequent invocation have different
strict delete guards. Only the final call can be in tail position. -/
theorem private_and_invoked (r : Realm) (path : List Nat) (tail : Bool) :
    validDeleteOperand true (root member) = false ∧
    validDeleteOperand true (root call) = true ∧
    LoopAudit.compile r {} (root member) path {strict := true} tail =
      .ok (.expr {
        code := .optionalChain rhs.code (.privateName Checks.ClassSyntax.xName) []
        privateRef := true}) ∧
    LoopAudit.compile r {} (root call) path {strict := true} tail =
      .ok (.expr {
        code := .optionalChain rhs.code (.privateName Checks.ClassSyntax.xName)
          [.call [] tail]}) := by
  cases tail <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Checks.LeftSupport
