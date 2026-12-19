import Ecma262.Runtime.ExpressionCoverage.Arguments.Evaluation
import Checks.ArgumentAudit
import Checks.AtomSupport

namespace Checks.ArgumentsSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar ExpressionCoverage Runtime.ArgumentAudit
open Checks.AtomSupport (context valid input_of_parse)
open Checks.ArgumentAudit (parsed comma dots nullRhs)
open Checks.CallAudit (nullT)
open Checks.ClassSyntax (lp rp)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable (r : Realm) (strict : Bool)

def empty : Parse {} .Arguments [] [lp,rp] := Checks.CallAudit.emptyArgs (rest := []) .done

theorem no_operands : ArgsReady (context r strict) (root empty) := by
  have input : Input (context r strict) .Arguments (root empty) :=
    input_of_parse (ctx := context r strict) empty [] (valid rfl (by cases strict <;> rfl))
  apply Arguments.ready input
  intro x op
  obtain ⟨path,args,a,layout,member,_⟩ := op
  have shape : Layout (root empty) path [] := .empty rfl rfl
  cases Arguments.unique shape layout
  contradiction

def firstSpread : Parse {} .ArgumentList [] [dots,nullT] := by
  refine Derivation.call (part := [dots,nullT]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  exact nullRhs (rest := []) .done

def one : Parse {} .Arguments [] [lp,dots,nullT,rp] := by
  refine Derivation.call (part := [lp,dots,nullT,rp]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl .done
  refine Derivation.call (part := [dots,nullT]) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl ?_) rfl (.skip (.word rfl .done))
  exact nullRhs (rest := [rp]) .done

def nullValue : Syntax.Expr := {code := .literal .null}

def firstArg : Node := (AnnexC.occurrence (root firstSpread) [1]).get (by rfl)

def spreadArg : Node := (AnnexC.occurrence (root one) [1,1]).get (by rfl)

theorem leading :
    ArgsReady (context r strict) (root one) ∧ ArgsReady (context r strict) (root firstSpread) := by
  have p : Input (context r strict) .Arguments (root one) :=
    input_of_parse (ctx := context r strict) one [] (valid rfl (by cases strict <;> rfl))
  have l : Input (context r strict) .ArgumentList (root firstSpread) :=
    input_of_parse (ctx := context r strict) firstSpread [] (valid rfl (by cases strict <;> rfl))
  have arg : Typed (context r strict) spreadArg := by
    intro path tail
    cases strict <;> cases tail <;> exact ⟨nullValue,rfl,rfl,rfl,rfl⟩
  refine ⟨Arguments.ready p ?_,Arguments.listReady l ?_⟩
  · rintro _ ⟨path,_,_,layout,mem,rfl⟩ _
    have loc : Layout (root one) path [⟨spreadArg,1::1::path,true⟩] :=
      .parens rfl (.spread rfl) rfl
    cases Arguments.unique loc layout
    cases List.mem_singleton.mp mem
    exact arg
  · rintro _ ⟨path,_,_,layout,mem,rfl⟩ _
    have loc : Layout (root firstSpread) path [⟨firstArg,1::path,true⟩] := by exact .spread rfl
    cases Arguments.unique loc layout
    cases List.mem_singleton.mp mem
    change Typed _ firstArg
    intro whereAt tail
    cases strict <;> cases tail <;> exact ⟨nullValue,rfl,rfl,rfl,rfl⟩

def leftNull := (AnnexC.occurrence (root parsed) [1,0,0,0]).get (by rfl)
def rightNull := (AnnexC.occurrence (root parsed) [1,0,3]).get (by rfl)
def thisArg := (AnnexC.occurrence (root parsed) [1,2]).get (by rfl)

def slots (path : List Nat) : List Element :=
  [⟨leftNull,0::0::0::1::path,false⟩,⟨rightNull,3::0::1::path,true⟩,
    ⟨thisArg,2::1::path,false⟩]

theorem actual (path : List Nat) : Layout (root parsed) path (slots path) :=
  .trailing rfl (.more (.moreSpread .single rfl rfl) rfl) rfl rfl

theorem operands : Arguments.Ready (context r strict) (root parsed) := by
  rintro _ ⟨path,_,_,layout,mem,rfl⟩ _
  cases Arguments.unique (actual path) layout
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  all_goals intro site tail; cases strict <;> cases tail
  all_goals first | exact ⟨nullValue,rfl,rfl,rfl,rfl⟩ | exact ⟨Checks.PatternAudit.rhs,rfl,rfl,rfl,rfl⟩

theorem input : Input (context r strict) .Arguments (root parsed) :=
  input_of_parse (ctx := context r strict) parsed [] (valid rfl (by cases strict <;> rfl))

theorem mixed :
    ArgsReady (context r strict) (root parsed) ∧
    Input (context r strict) .AssignmentExpression rightNull ∧
    Input (context r strict) .AssignmentExpression thisArg ∧
    (∀ path, ((slots path).map Element.path).Nodup) := by
  have valid := input r strict
  have saw : Arguments.Operand (root parsed) rightNull :=
    ⟨[],_,_,actual [],.tail _ (.head _),rfl⟩
  have last : Arguments.Operand (root parsed) thisArg :=
    ⟨[],_,_,actual [],.tail _ (.tail _ (.head _)),rfl⟩
  exact ⟨Arguments.ready valid (operands r strict),saw.input valid (.inl rfl),
    last.input valid (.inl rfl),fun path => Arguments.distinct (actual path)⟩

/-- In (null,...null,this,) evaluation fails at the second site before
resolving this. The effect equality quantifies over the entire heap. -/
theorem abrupt (δ : Dispatch) (path : List Nat) :
    ∃ f, Compiles r {} {} f (slots path) ∧
      arguments δ r (IR.Arg.denoteAll r ((slots path).map (item f))) [] =
        ReferenceRecords.failure .typeError := by
  obtain ⟨_,f,layout,_,compiled,_,_,eval⟩ := Arguments.evaluation
    (input r false) (.inl rfl) (operands r false) path
  cases Arguments.unique (actual path) layout
  exact ⟨f,compiled,(eval δ).symm.trans (Checks.ArgumentAudit.null_source {} path)⟩

end Checks.ArgumentsSupport
