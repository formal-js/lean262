module

public import Ecma262.Runtime.ArrayFolds.Search
public import Ecma262.Runtime.ArrayFolds.Ledger
public import Ecma262.Runtime.ArrayFolds.Public

@[expose] public section

namespace Ecma262.Runtime.ArrayFolds.Sparse
open StandardConstructors.Generic ArrayInstances ReferenceRecords WeakConstructors
open RegExpReplaceAudit (readKey)
open ArrayFn (number)
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {h : Heap} {n i : Nat} {c : Cell} {o cb : ObjectId} {k : Key} {initial r : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- An ordinary, non-callable array-like receiver with a mutable length
and no indexed properties anywhere on its prototype chain. -/
structure Shape (c : Cell) (n : Nat) : Prop where
  kind : c.flavor = .ordinary
  plain : c.typedArray = none
  inactive : c.callable = false
  proto : c.base.prototype = none
  len : c.base.own lengthKey = some (lengthProp n true)
  holes : ∀ k, k ≠ lengthKey → c.base.own k = none

theorem sized_shape (n : Nat) : Shape (sized n true) n :=
  ⟨rfl,rfl,rfl,rfl,(size n true).2.2.1,(size n true).2.2.2⟩

theorem Shape.shrink (shape : Shape c n) (m : Nat) : Shape (lengthCell c m) m := by
  refine ⟨shape.kind,shape.plain,shape.inactive,shape.proto,?_,?_⟩
  · simp [lengthCell,Ordinary.put]
  intro k ne
  simp [lengthCell,Ordinary.put,ne,shape.holes k ne]

theorem Shape.snapshot (shape : Shape c n) (found : h.objects o = some c) (small : n < 2^32) :
    ArrayPublic.receiver dispatch r (.object o) h h (.ok (o,n)) := by
  rw [←ArrayPublic.run_receiver]
  exact asReceiver found shape.kind shape.plain shape.len small r

theorem key (bound : i < 2^32-1) : ∃ k, Index.Spelling k i ∧ k ≠ lengthKey := by
  obtain ⟨s,repr⟩ := Number.ToString.total (Number.ofInt i) decimal
  have spell : Index.Spelling (.str s) i := ⟨s,rfl,Index.ofInt_digits i (by omega) repr⟩
  let choice : NumericText.Choice := fun _ _ => false
  exact ⟨_,spell,not_length ((Index.fast_path choice _ i).mpr
    ((Index.array_iff choice _ i).mpr ⟨spell,bound⟩))⟩

theorem Shape.absent (shape : Shape c n) (found : h.objects o = some c) (ne : k ≠ lengthKey) :
    method dispatch o (.has k) h h (.ok false) ∧ readKey dispatch o k h h (.ok .undefined) := by
  have own : Runs dispatch h (invoke o (.own k)) h (.ok none) := by
    refine .step (.invoke found (body := .done none) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,shape.kind,shape.plain,objectDispatch,ordinaryBody,
      shape.holes k ne]
  have proto : Runs dispatch h (invoke o .getProto) h (.ok none) := by
    refine .step (.invoke found (body := .done none) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,shape.kind,shape.plain,objectDispatch,ordinaryBody,shape.proto]
  constructor
  · refine ⟨c,ordinaryHas o k,found,?_,?_⟩
    · simp [ecmaDispatch,runtimeDispatch,shape.kind,shape.plain,objectDispatch,ordinaryBody]
    simp only [ordinaryHas,hasOwnProperty,Bind.bind,Program.bind_assoc]
    apply Runs.bind_normal own
    apply Runs.bind_normal (a := false) (h' := h) .done
    exact Runs.bind_normal proto .done
  · refine ⟨c,ordinaryGet o k (.object o),found,?_,?_⟩
    · simp [ecmaDispatch,runtimeDispatch,shape.kind,shape.plain,objectDispatch,ordinaryBody]
    apply Runs.bind_normal own
    exact Runs.bind_normal proto .done

theorem Shape.all_missing (shape : Shape c n) (found : h.objects o = some c)
    (xs : List Nat) (bound : ∀ i ∈ xs, i < 2^32-1) (a : Option Value) (callback : Value) :
    History dispatch o callback xs a h a h [] [] := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    obtain ⟨k,spell,ne⟩ := key (bound _ (.head _))
    have no : probe dispatch o i h h (.ok none) :=
      probe_ok.mpr ⟨_,spell,.inl ⟨(shape.absent found ne).1,rfl⟩⟩
    exact .cons no ⟨rfl,rfl⟩ (ih (fun j mem => bound j (.tail _ mem)))

theorem Shape.remove (shape : Shape c n) (found : h.objects o = some c) (ne : k ≠ lengthKey) :
    Runs dispatch h (deletePropertyOrThrow o k) (h.set o c) (.ok ()) := by
  refine .step (response := .ok true) (.invoke found
    (body := saveChange o c (true,c.base)) ?_ (.step (.write found) .done)) .done
  simp [ecmaDispatch,runtimeDispatch,shape.kind,shape.plain,objectDispatch,ordinaryBody,
    Ordinary.delete,shape.holes k ne]

theorem Shape.pop (shape : Shape c (n+1)) (found : h.objects o = some c)
    (small : n+1 < 2^32) :
    Runs dispatch h (ArrayFn.pop r (.object o))
      ((h.set o c).set o (lengthCell c n)) (.ok .undefined) := by
  obtain ⟨k,spell,ne⟩ := key (i := n) (by omega)
  have get : Runs dispatch h (Runtime.get o k) h (.ok .undefined) := by
    change run dispatch (invoke o (.get k (.object o))) _ _ _
    rw [run_invoke]
    exact (shape.absent found ne).2
  have fmt : Runs dispatch h (indexKey n) h (.ok k) := by
    change run dispatch (indexKey n) _ _ _
    rw [key_effect (by omega) r]
    exact ⟨rfl,_,rfl,spell⟩
  apply Runs.bind_normal (asReceiver found shape.kind shape.plain shape.len small r)
  apply Runs.bind_normal fmt
  apply Runs.bind_normal get
  apply Runs.bind_normal (shape.remove found ne)
  exact Runs.bind_normal (storeLength (Heap.get_set h o c) shape.kind shape.plain shape.len n) .done

end Ecma262.Runtime.ArrayFolds.Sparse
