module

public import Ecma262.Runtime.ArrayEnds
public import Ecma262.Runtime.ArrayLiteralAudit.Boundaries

@[expose] public section

namespace Ecma262.Runtime.ArrayEnds.Boundary
open ReferenceRecords DestructuringAudit.Fresh ArrayInstances ArrayMoves
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
set_option maxHeartbeats 2000000

abbrev maximum : Nat := 2^32 - 1

def full : Cell := {base := arrayBase none maximum,flavor := .array}

theorem ready : Ready full maximum := by
  have valid := Invariants.new_array none maximum (by decide)
  refine ⟨valid,shape_at valid ⟨by decide,array_new_length _ _⟩,rfl,?_⟩
  intro k p ne found
  simp [full,arrayBase,Ordinary.put,Ordinary.create,ne] at found

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {h z : Heap} {o : ObjectId} {s : JSString} {c : Cell}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem read (found : h.objects o = some full) (r : Realm) :
    ArrayPublic.receiver dispatch r (.object o) h h (.ok (o,maximum)) := by
  rw [← ArrayPublic.run_receiver]
  have getLen : Runs dispatch h (get o lengthKey) h (.ok (.number (Number.ofInt maximum))) := by
    refine .step (.invoke found (body := ordinaryGet o lengthKey (.object o)) rfl ?_) .done
    refine .step (.invoke found (body := .done (full.base.own lengthKey)) rfl .done) ?_
    rw [ready.shape.length]; exact .done
  have len : Runs dispatch h (lengthOfArrayLike r o) h (.ok maximum) := by
    apply Runs.bind_normal getLen
    obtain ⟨j,eq⟩ := Index.representable maximum (by decide)
    have bits : (Number.ofInt maximum).intForBits = (maximum : Int) := by
      rw [Index.exact_integer eq,Number.intForBits,eq,Nat.mul_div_cancel _ (by decide : 0 < Number.scale)]
      rfl
    have coerce : toIntegerOrInfinity r.options (.number (Number.ofInt maximum)) =
        .done (.finite maximum) := by
      rw [Index.exact_integer eq] at bits ⊢
      exact congrArg (fun z => Eval.done (Extended.finite z)) bits
    rw [toLength,coerce]
    change Runs _ _ (.done (Number.ofInt maximum).intForBits.toNat) _ _
    rw [bits]
    exact .done
  exact Runs.bind_normal (k := fun n => .done (o,n)) len .done

def changed (s : JSString) (v : Value) := install full maximum maximum (.str s) v

theorem write (found : h.objects o = some full) (v : Value)
    (fmt : Number.ToString (Number.ofInt maximum) decimal s) :
    writeAt dispatch o maximum v h (h.set o (changed s v)) (.ok ()) := by
  have ne := not_length fmt
  have absent : full.base.own (.str s) = none := by
    simp [full,arrayBase,Ordinary.put,Ordinary.create,ne]
  have ask : Runs dispatch h (invoke o (.own (.str s))) h (.ok none) := by
    refine .step (.invoke found (body := .done (full.base.own (.str s))) rfl ?_) .done
    rw [absent]; exact .done
  have create : Runs dispatch h (createDataProperty o (.str s) v) (h.set o (changed s v)) (.ok true) := by
    refine .step (.invoke found (body := arrayDefine
      ((h.contexts.head?.map ExecutionContext.realm).getD initial) o full (.str s) (dataDescriptor v))
      rfl ?_) .done
    rw [define_nonindex found ne (by rw [classification fmt]; rfl)]
    simp only [Ordinary.defineOwnProperty,ready.allows ne v]
    exact ⟨rfl,trivial⟩
  refine .inl ⟨h,.str s,⟨rfl,s,fmt,rfl⟩,?_⟩
  dsimp only
  rw [← set_eq]
  refine Runs.step (response := .ok true) (.invoke found
    (body := ordinarySet o (.str s) v (.object o)) rfl ?_) .done
  apply Runs.bind_normal ask
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  refine .step (.invoke found (body := .done (full.base.own (.str s))) rfl .done) ?_
  rw [absent]
  exact create

theorem too_long (found : h.objects o = some c) (shape : Ready c maximum) :
    ArrayEnds.resize dispatch o (maximum+1) h h (.error (.fault .rangeError)) := by
  have bad : Runs dispatch h (LiteralObjects.accumulateElision o maximum 1)
      h (.error (.fault .rangeError)) :=
    (ArrayLiteralAudit.holes_iff (i := maximum) (TemplateAudit.ecma initial opts host policy)
      found shape 1).mpr (by rw [ite_eq_right (by decide : ¬ maximum + 1 < 2^32)]; exact ⟨rfl,rfl⟩)
  simp only [LiteralObjects.accumulateElision,Bind.bind,Conventions.question_iff] at bad
  rcases bad with ⟨_,_,_,impossible⟩ | ⟨_,failed,eq⟩
  · cases impossible
  · cases eq
    rw [ArrayEnds.resize,← set_eq]
    exact failed

/-- The maximum array length is below the safe-integer limit of push.
The first Set therefore succeeds at a non-index key. The second Set
fails in ArraySetLength without rolling back the first one. -/
theorem partial_write (found : h.objects o = some full) (v : Value)
    (fmt : Number.ToString (Number.ofInt maximum) decimal s) (r : Realm) :
    push dispatch r (.object o) [v] h (h.set o (changed s v)) (.error (.fault .rangeError)) ∧
    (changed s v).base.own lengthKey = some (lengthProp maximum true) ∧
    (changed s v).base.own (.str s) = some (data v) ∧ Ordinary.arrayIndex (.str s) = none := by
  have post := ready.install fmt v
  refine ⟨?_,post.ready.shape.length,post.written,by rw [classification fmt]; rfl⟩
  refine .inl ⟨h,(o,maximum),read found r,?_⟩
  change actions [writeAt dispatch o maximum v,ArrayEnds.resize dispatch o (maximum+1)]
    (success (ArrayFn.number (maximum+1))) h (h.set o (changed s v)) (.error (.fault .rangeError))
  exact .inl ⟨_,(),write found v fmt,.inr ⟨_,too_long (Heap.get_set ..) post.ready,rfl⟩⟩

end Ecma262.Runtime.ArrayEnds.Boundary
