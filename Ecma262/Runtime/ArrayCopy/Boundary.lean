module

public import Ecma262.Runtime.ArrayMoves.Dense
public import Ecma262.Runtime.ArrayCopy
public import Ecma262.Runtime.ArrayEnds.Public

@[expose] public section

namespace Ecma262.Runtime.ArrayCopy.Boundary
open ReferenceRecords ArraySplice ArrayEnds.Boundary
open DestructuringAudit.Fresh (ready_new)
open ArrayInstances (initial)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {r base : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {h z : Heap} {o a : ObjectId} {k : Key} {n : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy

theorem missing (found : h.objects o = some full) (ne : k ≠ lengthKey) :
    method dispatch o (.get k (.object o)) h h (.ok .undefined) ∧
    method dispatch o (.has k) h h (.ok false) := by
  have own : Runs dispatch h (invoke o (.own k)) h (.ok none) := by
    refine .step (.invoke found (body := .done (full.base.own k)) rfl ?_) .done
    simp [full,arrayBase,Ordinary.put,Ordinary.create,ne]
    exact .done
  have proto : Runs dispatch h (invoke o .getProto) h (.ok none) :=
    .step (.invoke found (body := .done none) rfl .done) .done
  constructor
  · refine ⟨full,ordinaryGet o k (.object o),found,rfl,?_⟩
    apply Runs.bind_normal own
    exact Runs.bind_normal proto .done
  · refine ⟨full,ordinaryHas o k,found,rfl,?_⟩
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,Program.bind_assoc]
    apply Runs.bind_normal own
    apply Runs.bind_normal (a := false) (h' := h) .done
    exact Runs.bind_normal proto .done

theorem new_array (found : h.objects o = some full) (room : n < 2^32) (free : h.objects a = none) :
    ArrayPublic.species dispatch r o n h (h.set a (initial r n)) (.ok a) := by
  have getCtor : method dispatch o (.get (key "constructor") (.object o)) h h (.ok .undefined) :=
    (missing found (by decide +kernel)).1
  refine .inl ⟨h,true,⟨full,.done true,found,rfl,.done⟩,?_⟩
  simp only [ite_true]
  refine .inl ⟨h,.undefined,getCtor,?_⟩
  simp only [ArrayPublic.Species.normalized,slot,followed_success,Bool.false_eq_true,
    ite_false,ArrayPublic.Species.selected,ArrayPublic.Species.instantiate,ite_true,
    ArrayPublic.Species.ordinary,show ¬ n > 2^32-1 by omega]
  exact ⟨a,free,rfl,rfl⟩

theorem holes (found : h.objects o = some full) (xs : List Nat) :
    Prefix dispatch (xs.map fun i => .sparse o a (start+i) (n+i)) h h := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons ?_ ih
    obtain ⟨s,fmt⟩ := Number.ToString.total (.ofInt (start+x)) decimal
    rw [act,ArrayMoves.rendered]
    exact ⟨s,fmt,.inl ⟨_,false,(missing found (DestructuringAudit.Fresh.not_length fmt)).2,
      rfl,rfl⟩⟩

theorem spread (found : h.objects o = some full) (room : n+maximum < 2^53) :
    Added dispatch r a (.object o) n h h maximum := by
  obtain ⟨m,⟨eq,_⟩,length⟩ := ArrayPublic.receiver_ok.mp
    (ArrayEnds.Boundary.read (initial := base) (opts := opts) (host := host) (policy := policy) found r)
  subst m
  refine .spread ?_ length room (holes found _)
  have flag : method dispatch o (.get (.sym r.isConcatSpreadableSymbol) (.object o)) h h (.ok .undefined) :=
    (missing found (by intro eq; cases eq)).1
  refine .inl ⟨_,.undefined,flag,?_⟩
  simp only [ne_eq,not_true_eq_false,ite_false]
  exact ⟨full,.done true,found,rfl,.done⟩

open ArrayLiteralAudit (extended setting)
open ArrayMoves (update_ok update_error)
theorem fill_length (found : h.objects a = some (initial r 0)) :
    act dispatch (.length a maximum) h (h.set a (extended (initial r 0) maximum)) (.ok ()) := by
  obtain ⟨_,use⟩ := TemplateAudit.ecma base opts host policy h a _ (ready_new r).valid
  rw [act,ArrayMoves.put,update_ok,← run_invoke,run,setting found use (ready_new r).shape
    (Nat.zero_le _)]
  exact ⟨rfl,rfl⟩

theorem bad_length (found : h.objects a = some (initial r 0)) (big : 2^32 ≤ n) :
    act dispatch (.length a n) h h (.error (.fault .rangeError)) := by
  obtain ⟨_,use⟩ := TemplateAudit.ecma base opts host policy h a _ (ready_new r).valid
  apply update_error.mpr
  left
  rw [← run_invoke,run,setting found use (ready_new r).shape (Nat.zero_le _),
    ite_eq_right (Nat.not_lt.mpr big)]
  exact ⟨rfl,rfl⟩

theorem one (found : h.objects o = some full) (free : h.objects a = none) :
    let fresh := h.set a (initial r 0)
    concat dispatch r (.object o) [] h (fresh.set a (extended (initial r 0) maximum))
      (.ok (.object a)) := by
  intro fresh
  have ne : o ≠ a := by rintro rfl; rw [found] at free; contradiction
  have still : fresh.objects o = some full := (Heap.get_other _ _ _ _ ne).trans found
  refine .inl ⟨_,o,⟨rfl,rfl⟩,.inl ⟨fresh,a,new_array found (by decide) free,?_⟩⟩
  exact collected.mpr ⟨_,_,.cons (spread still (by decide)) .nil,fill_length (Heap.get_set ..),rfl⟩

theorem twice (found : h.objects o = some full) (free : h.objects a = none) :
    concat dispatch r (.object o) [.object o] h (h.set a (initial r 0))
      (.error (.fault .rangeError)) := by
  let fresh := h.set a (initial r 0)
  have ne : o ≠ a := by rintro rfl; rw [found] at free; contradiction
  have still : fresh.objects o = some full := (Heap.get_other _ _ _ _ ne).trans found
  refine .inl ⟨_,o,⟨rfl,rfl⟩,.inl ⟨fresh,a,new_array found (by decide) free,?_⟩⟩
  refine failed.mpr (.inr ⟨_,_,.cons (spread still (by decide)) (.cons (spread still
    (by decide)) .nil),?_⟩)
  exact bad_length (r := r) (Heap.get_set ..) (by decide)

theorem whole_slice (found : h.objects o = some full) (free : h.objects a = none) :
    let c := initial r maximum
    slice dispatch r (.object o) .undefined .undefined h ((h.set a c).set a (extended c maximum))
      (.ok (.object a)) := by
  intro c
  have ne : o ≠ a := by rintro rfl; rw [found] at free; contradiction
  have still : (h.set a c).objects o = some full := (Heap.get_other _ _ _ _ ne).trans found
  have zero : ArrayMoves.clamped dispatch r .undefined maximum = success 0 := by
    unfold ArrayMoves.clamped
    have conv : OperatorsAudit.coercion dispatch (toIntegerOrInfinity r.options .undefined) =
        success (.finite 0) := rfl
    rw [conv,followed_success]
    simp [ArrayMoves.clamp]
  have shape : DestructuringAudit.Fresh.Ready c maximum :=
    (StandardConstructors.Array.fresh r r.arrayProto (by decide : maximum < 2^32)).ready
  obtain ⟨_,use⟩ := TemplateAudit.ecma base opts host policy (h.set a c) a _ shape.valid
  refine .inl ⟨_,(o,maximum),ArrayEnds.Boundary.read found r,?_⟩
  simp only [zero,ArrayMoves.finishAt,ite_true,followed_success,Nat.sub_zero]
  refine .inl ⟨_,a,new_array found (by decide) free,
    .inl ⟨_,(),steps_ok.mpr (holes still _),.inl ⟨_,(),?_,rfl,rfl⟩⟩⟩
  rw [act,ArrayMoves.put,update_ok,← run_invoke,run,setting (Heap.get_set ..) use shape.shape
    (Nat.le_refl _)]
  exact ⟨rfl,rfl⟩

open WeakConstructors (enter)
open Flatten (Installed publicCall)
def program (r : Realm) : Program Value := do
  let x ← prepare r
  publicCall r (lit "concat") (.object x) [.object x]

/-- Both copies finish normally, visiting the same source twice. The
safe-integer check never fails. Only the final length Set raises, leaving
the unpublished target exactly as it was allocated. -/
theorem public_twice (ins : Installed r h) (free : h.objects o = none)
    (slotA : h.objects a = none) (slotE : h.objects err = none)
    (ao : a ≠ o) (eo : err ≠ o) (ea : err ≠ a) :
    ∃ final, Runs dispatch h (program r) final (.error (.thrown (.object err))) ∧
      final.contexts = h.contexts ∧ final.objects o = some full ∧
      final.objects a = some (initial r 0) ∧
      final.objects err = some (errorCell (r.errorProto (.native .rangeError))) := by
  let g := prepared r h o
  have same (i : ObjectId) (diff : i ≠ o) : g.objects i = h.objects i :=
    (Heap.get_other _ _ _ _ diff).trans (Heap.get_other _ _ _ _ diff)
  have installed : Installed r g := ins.after (fun i live => same i (by rintro rfl; exact live free))
  obtain ⟨fn,_,law⟩ := installed_concat (initial := base) (opts := opts) (host := host)
    (policy := policy) (recv := .object o) (args := [.object o]) installed
  let e := enter g r fn
  let mid := e.set a (initial r 0)
  let last := mid.set err (errorCell (r.errorProto (.native .rangeError)))
  have first : e.objects o = some full := Heap.get_set ..
  have vacant : e.objects a = none := (same a ao).trans slotA
  have available : mid.objects err = none :=
    (Heap.get_other e a err _ ea).trans ((same err eo).trans slotE)
  refine ⟨{last with contexts := g.contexts},?_,rfl,?_,?_,Heap.get_set ..⟩
  · apply Runs.bind_normal (ready_run r free)
    apply (law _ _).mpr
    exact ⟨mid,last,.fault .rangeError,twice first vacant,⟨err,available,rfl,rfl⟩,rfl⟩
  · exact (Heap.get_other mid err o _ eo.symm).trans
      ((Heap.get_other e a o _ ao.symm).trans first)
  · exact (Heap.get_other mid err a _ ea.symm).trans (Heap.get_set ..)

end Ecma262.Runtime.ArrayCopy.Boundary
