import Ecma262.Runtime.ArgumentAudit
import Checks.CallAudit

namespace Checks.ArgumentAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ArgumentAudit
open ReferenceRecords
open Checks.ClassSyntax (MatchNT lp rp)
open Checks.CallAudit (nullT nullMember)
open Checks.PatternAudit (thisT thisRhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def comma : Token := {text := [44]}
def dots : Token := {text := [46,46,46]}

def nullRhs : MatchNT .AssignmentExpression [nullT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 17 prefixRule [nullT] leaving rest
  exact nullMember (rest := rest) .done

def prior : MatchNT .ArgumentList [nullT] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (nullRhs (rest := rest) .done) rfl next

def spreadList : MatchNT .ArgumentList [nullT,comma,dots,nullT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [nullT,comma,dots,nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl next
  exact prior (rest := comma :: dots :: nullT :: rest)
    (.word rfl (.word rfl (nullRhs (rest := rest) .done)))

def withThis : MatchNT .ArgumentList [nullT,comma,dots,nullT,comma,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [nullT,comma,dots,nullT,comma,thisT]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  exact spreadList (rest := comma :: thisT :: rest) (.word rfl (thisRhs (rest := rest) .done))

def parsed : Parse {} .Arguments [] [lp,nullT,comma,dots,nullT,comma,thisT,comma,rp] := by
  refine Derivation.call (part := [lp,nullT,comma,dots,nullT,comma,thisT,comma,rp]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word rfl (withThis (rest := [comma,rp]) (.take (.word rfl (.word rfl .done))))

def code : List IR.Arg :=
  [.single (.literal .null),.spread (.literal .null),.single .this]

/-- The evaluations of the lowered arguments. -/
def items (r : Realm) : List ArgumentItem := IR.Arg.denoteAll r code

theorem items_eq (r : Realm) : items r =
    [.single (.done (.value .null)),.spread (.done (.value .null)),
      .single (do return .value (← resolveThisBinding))] := rfl

theorem translated (r : Realm) (opts : ScriptSyntax.Options) (path : List Nat) :
    ScriptSyntax.translateBody r {} opts (root parsed) path =
      .ok (.part (.arguments code)) := by rfl

variable {δ : Dispatch} {r : Realm} {h final : Heap} {source : Value}

theorem null_spread (rest : List ArgumentItem) :
    run δ (argumentListEvaluation r (.single (.done (.value .null)) ::
      .spread (.done (.value .null)) :: rest)) = ReferenceRecords.failure .typeError := by
  simp only [run_arguments,arguments,extend,evaluateValue,run_done,valueOf,ReferenceRecords.get,
    followed_success,sync,syncMethod,objectFor,followed_failure]

/-- In (null,...null,this,) the failed spread prevents even a read of
the current context. This holds on every heap, including an empty stack. -/
theorem null_source (opts : ScriptSyntax.Options) (path : List Nat) :
    Evaluates δ r opts {} (root parsed) path = ReferenceRecords.failure .typeError := by
  funext h final out
  apply propext
  unfold Evaluates
  rw [translated]
  change _ ↔ ReferenceRecords.failure (α := List Value) .typeError h final out
  have eq : run δ (argumentListEvaluation r (items r)) = ReferenceRecords.failure .typeError := by
    rw [items_eq]; exact null_spread _
  rw [← eq]
  constructor
  · rintro ⟨_,e,steps⟩
    cases e
    exact steps
  · exact fun steps => ⟨_,rfl,steps⟩

/-- A direct eval with a normal first argument still fails because the
second argument is a spread of null. -/
example (i : EnvId) (strict tail : Bool) :
    applyArgs δ r strict tail (items r) (.object r.evalFunction)
      (.ref ⟨.binding i (lit "eval"),strict⟩) = ReferenceRecords.failure .typeError := by
  have eq : arguments δ r (items r) [] = ReferenceRecords.failure .typeError := by
    rw [← run_arguments,items_eq]
    exact null_spread _
  have test : direct r (.object r.evalFunction) (.ref ⟨.binding i (lit "eval"),strict⟩) = true := by
    simp [direct]
  rw [applyArgs,ite_eq_left test,eq,followed_failure]

theorem getter_throws
    (next : nextObject δ it none h afterNext (.ok obj))
    (done : method δ obj (.get (key "done") (.object obj)) afterNext afterDone
      (.ok (.boolean false)))
    (value : method δ obj (.get (key "value") (.object obj)) afterDone final (.error err)) :
    stepValue δ r it h final (.error err) := by
  rw [stepValue,followed_error]
  refine .inr ⟨afterDone,some obj,?_,followed_error.mpr (.inl value)⟩
  rw [stepObject,followed_ok]
  refine ⟨_,_,next,followed_ok.mpr ⟨_,false,?_,rfl,rfl⟩⟩
  exact followed_ok.mpr ⟨_,_,done,rfl,rfl⟩

/-- Failure of the value getter sets the iterator's [[Done]]. -/
example (next : nextObject δ it none h afterNext (.ok obj))
    (done : method δ obj (.get (key "done") (.object obj)) afterNext afterDone
      (.ok (.boolean false)))
    (value : method δ obj (.get (key "value") (.object obj)) afterDone final (.error err)) :
    Runs δ h (it.stepValue r) final (.ok (it.finish,.error err)) :=
  iterator_finished.mpr ⟨getter_throws next done value,rfl⟩

/-- One spread yield is followed by a getter exception. Every effect
of that getter is retained, and no subsequent argument is needed. -/
theorem partial_spread (started : sync δ r source h initial (.ok it))
    (first : stepValue δ r it initial mid (.ok (some v)))
    (next : nextObject δ it none mid afterNext (.ok obj))
    (done : method δ obj (.get (key "done") (.object obj)) afterNext afterDone
      (.ok (.boolean false)))
    (value : method δ obj (.get (key "value") (.object obj)) afterDone final (.error err))
    (later : List ArgumentItem) :
    Runs δ h (argumentListEvaluation r (.spread (.done (.value source)) :: later)) final
      (.error err) := by
  rw [arguments_iff,arguments,followed_error]
  apply Or.inl
  simp only [extend,evaluateValue,run_done,valueOf,ReferenceRecords.get,followed_success]
  exact followed_error.mpr (.inr ⟨_,_,started,.yield first (.error (getter_throws next done value))⟩)

/-- Both primitive and object values are copied without coercion into
the enclosing list, before the trailing argument. -/
theorem finite_spread (started : sync δ r source h initial (.ok it))
    (first : stepValue δ r it initial mid (.ok (some v)))
    (second : stepValue δ r it mid last (.ok (some w)))
    (done : stepValue δ r it last final (.ok none)) :
    Runs δ h (argumentListEvaluation r [.single (.done (.value a)),
      .spread (.done (.value source)),.single (.done (.value b))]) final (.ok [a,v,w,b]) := by
  rw [arguments_iff]
  simp only [arguments,extend,evaluateValue,run_done,valueOf,ReferenceRecords.get,
    followed_success,followed_assoc]
  exact followed_ok.mpr ⟨_,_,started,followed_ok.mpr ⟨_,_,.yield first (.yield second (.done done)),
    rfl,rfl⟩⟩

end Checks.ArgumentAudit
