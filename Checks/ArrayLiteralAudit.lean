import Ecma262.Runtime.ArrayLiteralAudit
import Checks.ArgumentAudit

namespace Checks.ArrayLiteralAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ArrayLiteralAudit
open LiteralObjects ReferenceRecords ArrayInstances
open DestructuringAudit.Fresh (Ready lengthAfter ready_new install data)
open Checks.ClassSyntax (MatchNT)
open Checks.CallAudit (nullT)
open Checks.PatternAudit (thisT thisRhs lb rb)
open Checks.ArgumentAudit (comma dots nullRhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2200

def one : MatchNT .Elision [comma] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [comma]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl .done) rfl next

def two : MatchNT .Elision [comma,comma] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [comma,comma]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (one (rest := comma :: rest) (.word rfl .done)) rfl next

def start : MatchNT .ElementList [comma,comma,nullT] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [comma,comma,nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.take (two (rest := nullT :: rest) (nullRhs (rest := rest) .done))) rfl next

def trailing : Parse {} .ArrayLiteral [] [lb,comma,comma,nullT,comma,rb] := by
  exact Derivation.call (part := [lb,comma,comma,nullT,comma,rb]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.word rfl (start (rest := [comma,rb]) (.word rfl (.skip (.word rfl .done))))) rfl .done

def spread : MatchNT .SpreadElement [dots,nullT] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [dots,nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (nullRhs (rest := rest) .done)) rfl next

def middle : MatchNT .ElementList [comma,comma,nullT,comma,comma,dots,nullT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [comma,comma,nullT,comma,comma,dots,nullT]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl next
  exact start (rest := comma :: comma :: dots :: nullT :: rest)
    (.word rfl (.take (one (rest := dots :: nullT :: rest) (spread (rest := rest) .done))))

def allItems : MatchNT .ElementList [comma,comma,nullT,comma,comma,dots,nullT,comma,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [comma,comma,nullT,comma,comma,dots,nullT,comma,thisT])
    (ts := rest) (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  exact middle (rest := comma :: thisT :: rest) (.word rfl (.skip (thisRhs (rest := rest) .done)))

def tokens := [lb,comma,comma,nullT,comma,comma,dots,nullT,comma,thisT,comma,comma,rb]

def mixed : Parse {} .ArrayLiteral [] tokens := by
  refine Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  exact .word rfl (allItems (rest := [comma,comma,rb])
    (.word rfl (.take (one (rest := [rb]) (.word rfl .done)))))

def first : List LiteralElement := [.elision 2,.single (.done (.value .null))]
def rest : List LiteralElement :=
  [.elision 1,.spread (.done (.value .null)),
   .single (do return .value (← resolveThisBinding)),.elision 1]

/-- The lowered elements, which denote `first` and `rest`. -/
def firstCode : List IR.Element := [.elision 2,.single (.literal .null)]
def restCode : List IR.Element := [.elision 1,.spread (.literal .null),.single .this,.elision 1]

theorem first_denote (r : Realm) : firstCode.map (·.denote r) = first := rfl
theorem rest_denote (r : Realm) : (firstCode ++ restCode).map (·.denote r) = first ++ rest := rfl

variable {δ : Dispatch} {r : Realm} {h : Heap} {o : ObjectId}
    {opts : ScriptSyntax.Options} {path : List Nat}

theorem trailing_translation :
    ScriptSyntax.translateBody r {} opts (root trailing) path =
      .ok (.expr (expression firstCode)) := by rfl

theorem mixed_translation :
    ScriptSyntax.translateBody r {} opts (root mixed) path =
      .ok (.expr (expression (firstCode ++ restCode))) := by rfl

theorem first_run (arrays : TemplateAudit.Arrays δ) (h : Heap) (o : ObjectId) :
    ∃ after b, accumulate δ r o first 0 (h.set o (initial r 0)) after (.ok 3) ∧
      after.objects o = some b ∧ Ready b 3 ∧
      b.base.own (key "0") = none ∧ b.base.own (key "1") = none ∧
      b.base.own (key "2") = some (data .null) := by
  let a := initial r 0
  let g := extended a 2
  have initialOK : Ready a (lengthAfter 0) := ready_new r
  have gap : lengthWrite δ o (0+2) (h.set o a) ((h.set o a).set o g) (.ok 2) := by
    rw [← run_holes]
    exact (holes_iff arrays (Heap.get_set ..) initialOK 2).mpr ⟨rfl,rfl⟩
  have ok : Ready g (lengthAfter 2) := extend_ready (ready_new r) (by decide) (by decide)
  obtain ⟨s,fmt⟩ := Number.ToString.total (Number.ofInt (2 : Nat)) decimal
  have name : s = lit "2" := Subtype.ext ((Index.ofInt_digits 2 (by decide) fmt).trans
    (by decide +kernel))
  subst s
  let b := install g (lengthAfter 2) 2 (key "2") .null
  have wrote : store δ o 2 .null ((h.set o a).set o g) (((h.set o a).set o g).set o b) (.ok 3) := by
    rw [← run_single]
    exact (store_iff arrays (Heap.get_set ..) ok .null).mpr ⟨_,fmt,rfl,rfl⟩
  have post := ok.install fmt .null
  refine ⟨(((h.set o a).set o g).set o b),b,?_,Heap.get_set ..,post.ready,?_,?_,post.written⟩
  · simp only [first,accumulate,accumulateOne,evaluateValue,run_done,valueOf,
      ReferenceRecords.get,followed_success,ArgumentAudit.followed_done]
    exact followed_ok.mpr ⟨_,_,gap,wrote⟩
  · exact post.kept (key "0") (by decide) (by decide)
  · exact post.kept (key "1") (by decide) (by decide)

/-- [,,null,] creates two holes, one own data property and length 3. -/
theorem trailing_run (arrays : TemplateAudit.Arrays δ) (fresh : h.objects o = none) :
    ∃ after b, Evaluates δ r opts {} (root trailing) path h after (.ok (.object o)) ∧
      after.objects o = some b ∧ Ready b 3 ∧
      b.base.own (key "0") = none ∧ b.base.own (key "1") = none ∧
      b.base.own (key "2") = some (data .null) := by
  obtain ⟨after,b,steps,found,properties⟩ := first_run (r := r) arrays h o
  rw [compiled_execution trailing_translation,first_denote]
  exact ⟨_,b,followed_ok.mpr ⟨_,_,⟨o,fresh,rfl,rfl⟩,
    followed_ok.mpr ⟨_,_,steps,rfl,rfl⟩⟩,found,properties⟩

/-- [,,null,,...null,this,,] leaves a four-slot partial array and
throws before the this binding or the final elision is touched. -/
theorem mixed_run (arrays : TemplateAudit.Arrays δ) (fresh : h.objects o = none) :
    ∃ after b, Evaluates δ r opts {} (root mixed) path h after (.error (.fault .typeError)) ∧
      after.objects o = some b ∧ Ready b 4 ∧
      b.base.own (key "2") = some (data .null) ∧ b.base.own (key "3") = none := by
  obtain ⟨mid,b,steps,found,ok,_,_,two⟩ := first_run (r := r) arrays h o
  have gap : lengthWrite δ o (3+1) mid (mid.set o (extended b 4)) (.ok 4) := by
    rw [← run_holes]
    exact (holes_iff (i := 3) arrays found ok 1).mpr ⟨rfl,rfl⟩
  rw [compiled_execution mixed_translation,rest_denote]
  refine ⟨mid.set o (extended b 4),extended b 4,?_,Heap.get_set ..,extend_ready ok (by decide) (by decide),?_,?_⟩
  · rw [evaluate,followed_error]
    refine .inr ⟨_,_,⟨o,fresh,rfl,rfl⟩,followed_error.mpr (.inl ?_)⟩
    rw [append,followed_error]
    refine .inr ⟨_,_,steps,?_⟩
    simp only [rest,accumulate,accumulateOne,evaluateValue,run_done,valueOf,ReferenceRecords.get,
      followed_success,ArgumentAudit.sync,ArgumentAudit.syncMethod,objectFor,followed_failure]
    exact followed_error.mpr (.inr ⟨_,_,gap,rfl,rfl⟩)
  · simpa [extended,Ordinary.put,show key "2" ≠ lengthKey by decide] using two
  · have absent : b.base.own (key "3") = none := by
      apply Decidable.byContradiction
      intro present
      exact (Nat.lt_irrefl 3) (ok.shape.elements _ 3 (by decide +kernel) present)
    simpa [extended,Ordinary.put,show key "3" ≠ lengthKey by decide] using absent

/-- Starting at zero, an elision can take length to its exact maximum.
The next value defines a non-index data property. The following hole
then throws, retaining both the maximum length and the property. -/
theorem crossing (fresh : h.objects o = none) (host : Host) (policy : Option Sort.Policy) :
    ∃ after b s, Runs (ecmaDispatch r opts host policy) h
      (arrayLiteral r [.elision (2^32-1),.single (.done (.value .null)),.elision 1])
      after (.error (.fault .rangeError)) ∧
      Number.ToString (Number.ofInt (2^32-1 : Nat)) decimal s ∧ Ordinary.arrayIndex (.str s) = none ∧
      after.objects o = some b ∧ Ready b (2^32-1) ∧ b.base.own (.str s) = some (data .null) := by
  let d := ecmaDispatch r opts host policy
  have arrays : TemplateAudit.Arrays d := TemplateAudit.ecma r opts host policy
  let a := initial r 0
  let g := extended a (2^32-1)
  let firstHeap := (h.set o a).set o g
  have gap : lengthWrite d o (0+(2^32-1)) (h.set o a) firstHeap (.ok (2^32-1)) := by
    rw [← run_holes]
    exact (holes_iff (i := 0) arrays (Heap.get_set ..) (ready_new r) (2^32-1)).mpr ⟨rfl,rfl⟩
  have ok : Ready g (2^32-1) := extend_ready (ready_new r) (by decide) (by decide)
  obtain ⟨after,b,s,wrote,fmt,nonindex,found,ready,stored,_⟩ :=
    above_limit (h := firstHeap) (o := o) (i := 2^32-1) arrays (Heap.get_set ..) ok (by decide) .null
  have error : lengthWrite d o (2^32-1+1+1) after after (.error (.fault .rangeError)) := by
    rw [← run_holes]
    exact (holes_iff (i := 2^32-1+1) arrays found
      (by rw [show lengthAfter (2^32-1+1) = 2^32-1 by decide +kernel]; exact ready) 1).mpr ⟨rfl,rfl⟩
  refine ⟨after,b,s,?_,fmt,nonindex,found,ready,stored⟩
  change run d _ _ _ _
  rw [run_literal,evaluate,followed_error]
  refine .inr ⟨_,_,⟨o,fresh,rfl,rfl⟩,followed_error.mpr (.inl ?_)⟩
  simp only [accumulate,accumulateOne,evaluateValue,run_done,valueOf,ReferenceRecords.get,
    followed_success,ArgumentAudit.followed_done]
  change run d _ _ _ _ at wrote
  rw [run_single] at wrote
  exact followed_error.mpr (.inr ⟨_,_,gap,followed_error.mpr (.inr ⟨_,_,wrote,error⟩)⟩)

end Checks.ArrayLiteralAudit
