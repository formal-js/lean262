module

public import Ecma262.Runtime.StandardConstructors.Generic.Receivers

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}

open ArrayInstances
open DestructuringAudit.Fresh (data)

/-- Setting an absent index on an extensible ordinary object creates a
default data property and does not alter the ordinary length property. -/
def indexed (w : Bool) (v : Value) :=
  let c := sized 0 w
  {c with base := c.base.put (key "0") (data v)}

theorem indexed_props (w : Bool) (v : Value) :
    (indexed w v).base.own lengthKey = some (lengthProp 0 w) ∧
    (indexed w v).base.own (key "0") = some (data v) := by
  simp [indexed,Ordinary.put,(size 0 w).2.2.1,show lengthKey ≠ key "0" by decide]

theorem firstWrite (found : h.objects o = some (sized 0 w)) (v : Value) :
    Runs (ecmaDispatch caller opts host policy) h (set o (key "0") v true)
      (h.set o (indexed w v)) (.ok ()) := by
  let d := ecmaDispatch caller opts host policy
  have ask : Runs d h (invoke o (.own (key "0"))) h (.ok none) :=
    .step (.invoke found (body := .done none) rfl .done) .done
  have put : Runs d h (createDataProperty o (key "0") v) (h.set o (indexed w v)) (.ok true) :=
    .step (.invoke found (body := saveChange o (sized 0 w) (true,(indexed w v).base))
      rfl (.step (.write found) .done)) .done
  refine .step (response := .ok true) (.invoke found
    (body := ordinarySet o (key "0") v (.object o)) rfl ?_) .done
  apply Runs.bind_normal ask
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  exact put

theorem zeroKey (δ : Dispatch) (h : Heap) : Runs δ h (indexKey 0) h (.ok (key "0")) := by
  obtain ⟨k,idx,run⟩ := TemplateAudit.key_at δ h (i := 0) (by decide)
  rw [← index_unique idx (by decide +kernel : Ordinary.arrayIndex (key "0") = some 0)]
  exact run.run

theorem write_one (found : h.objects o = some (sized 0 w)) (v : Value) :
    Runs (ecmaDispatch caller opts host policy) h (writeItems o 0 [v])
      (h.set o (indexed w v)) (.ok ()) := by
  simp only [writeItems,List.zipIdx_cons,List.forIn_cons,Bind.bind,Program.bind_assoc]
  apply Runs.bind_normal (zeroKey _ _)
  exact Runs.bind_normal (firstWrite found v) .done

def inserted (v : Value) := lengthCell (indexed true v) 1

theorem inserted_props (v : Value) :
    (inserted v).base.own lengthKey = some (lengthProp 1 true) ∧
    (inserted v).base.own (key "0") = some (data v) := by
  simp [inserted,lengthCell,Ordinary.put,(indexed_props true v).2,show key "0" ≠ lengthKey by decide]

def addOp (front : Bool) : ArrayMethod := if front then .unshift else .push
def dropOp (front : Bool) : ArrayMethod := if front then .shift else .pop

theorem insert_one (r : Realm) (front : Bool) (found : h.objects o = some (sized 0 true)) (v : Value) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r (addOp front) (.object o) [v])
      ((h.set o (indexed true v)).set o (inserted v)) (.ok (number 1)) := by
  have write := write_one (caller := caller) (opts := opts) (host := host) (policy := policy) found v
  have length := storeLength (caller := caller) (opts := opts) (host := host) (policy := policy)
    (Heap.get_set h o (indexed true v)) rfl rfl (indexed_props true v).1 1
  have result := Runs.bind_normal (k := fun _ => Program.bind (setLength o 1)
    (fun _ => .done (number 1))) write (Runs.bind_normal length .done)
  cases front <;> apply Runs.bind_normal (asReceiver found rfl rfl (size 0 true).2.2.1 (by decide) r)
  · exact result
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
    exact result

/-- If length is read-only the ordinary index write is not rolled back
by the subsequent TypeError, for either insertion direction. -/
theorem frozen_insert (r : Realm) (front : Bool) (found : h.objects o = some (sized 0 false)) (v : Value) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r (addOp front) (.object o) [v])
      (h.set o (indexed false v)) (.error (.fault .typeError)) := by
  have write := write_one (caller := caller) (opts := opts) (host := host) (policy := policy) found v
  have length := frozenLength (caller := caller) (opts := opts) (host := host) (policy := policy)
    (Heap.get_set h o (indexed false v)) rfl rfl (indexed_props false v).1 1
  have result := Runs.bind_normal (k := fun _ => Program.bind (setLength o 1)
    (fun _ => .done (number 1))) write (Runs.bind_abrupt length)
  cases front <;> apply Runs.bind_normal (asReceiver found rfl rfl (size 0 false).2.2.1 (by decide) r)
  · exact result
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
    exact result

theorem drop_empty (r : Realm) (front : Bool) (found : h.objects o = some (sized 0 true)) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r (dropOp front) (.object o) [])
      (h.set o (lengthCell (sized 0 true) 0)) (.ok .undefined) := by
  cases front <;> apply Runs.bind_normal (asReceiver found rfl rfl (size 0 true).2.2.1 (by decide) r)
  all_goals exact Runs.bind_normal (storeLength found rfl rfl (size 0 true).2.2.1 0) .done

theorem frozen_drop (r : Realm) (front : Bool) (found : h.objects o = some (sized 0 false)) :
    Runs (ecmaDispatch caller opts host policy) h (arrayMethod r (dropOp front) (.object o) [])
      h (.error (.fault .typeError)) := by
  cases front <;> apply Runs.bind_normal (asReceiver found rfl rfl (size 0 false).2.2.1 (by decide) r)
  all_goals exact Runs.bind_abrupt (frozenLength found rfl rfl (size 0 false).2.2.1 0)

end Ecma262.Runtime.StandardConstructors.Generic
