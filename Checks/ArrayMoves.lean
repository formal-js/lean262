import Ecma262.Runtime.ArrayMoves
import Ecma262.Runtime.StandardConstructors.Generic.Receivers

namespace Ecma262.Runtime.ArrayMoves.Checks
open ReferenceRecords
open StandardConstructors.Generic (sized asReceiver readOwn)
open DestructuringAudit.Fresh (data)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {o : ObjectId} {v x : Value} {h : Heap}
local notation "D" => ecmaDispatch caller opts host policy

/-- Ordinary, null-prototype array-like with length two. Index zero is
absent. Index one is a non-writable, non-configurable own data property. -/
def sparse (v : Value) : Cell :=
  {base := (sized 2 false).base.put (key "1") ⟨.data v false,true,false⟩}

def written (v x : Value) : Cell :=
  {base := (sparse v).base.put (key "0") (data x)}

theorem properties (v x : Value) :
    (sparse v).base.own (key "0") = none ∧
    (written v x).base.own (key "0") = some (data x) ∧
    (written v x).base.own (key "1") = some ⟨.data v false,true,false⟩ := ⟨rfl,rfl,rfl⟩

private theorem one (r : Realm) : Index.IntegerIndex r.options.roundUp (key "1") 1 :=
  (Index.integer_iff _ _ _).mpr ⟨⟨_,rfl,by decide +kernel⟩,by decide⟩

private theorem initial (found : h.objects o = some (sparse v)) (r : Realm) :
    ArrayPublic.receiver D r (.object o) h h (.ok (o,2)) := by
  rw [← ArrayPublic.run_receiver]
  exact asReceiver found rfl rfl (w := false) rfl (by decide) r

private theorem absent (found : h.objects o = some (sparse v)) :
    method D o (.has (key "0")) h h (.ok false) := by
  refine ⟨_,ordinaryHas o (key "0"),found,rfl,?_⟩
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  exact .step (.invoke found (body := .done none) rfl .done) .done

private theorem exists_one (found : h.objects o = some (sparse v)) :
    method D o (.has (key "1")) h h (.ok true) := by
  refine ⟨_,ordinaryHas o (key "1"),found,rfl,?_⟩
  exact .step (.invoke found (body := .done (some ⟨.data v false,true,false⟩)) rfl .done) .done

private theorem read_one (found : h.objects o = some (sparse v)) :
    method D o (.get (key "1") (.object o)) h h (.ok v) := by
  rw [← run_invoke]
  exact readOwn found rfl rfl (w := false) (e := true) (config := false) rfl

private theorem write_zero (found : h.objects o = some (sparse v)) (x : Value) :
    put D o (key "0") x h (h.set o (written v x)) (.ok ()) := by
  refine update_ok.mpr ⟨_,ordinarySet o (key "0") x (.object o),found,rfl,?_⟩
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  exact .step (.invoke found (body := saveChange o (sparse v) (true,(written v x).base))
    rfl (.step (.write found) .done)) .done

private theorem reject_delete (found : h.objects o = some (written v x)) :
    update D o (.delete (key "1")) h h (.error (.fault .typeError)) := by
  exact update_error.mpr (.inr ⟨⟨_,saveChange o (written v x) (false,(written v x).base),
    found,rfl,.done⟩,rfl⟩)

private theorem reject_set (found : h.objects o = some (written v x)) :
    put D o (key "1") x h h (.error (.fault .typeError)) := by
  refine update_error.mpr (.inr ⟨⟨_,ordinarySet o (key "1") x (.object o),found,rfl,?_⟩,rfl⟩)
  exact .step (.invoke found (body := .done (some ⟨.data v false,true,false⟩)) rfl .done) .done

/-- The write into the lower hole precedes the failing upper deletion. -/
theorem reverse_partial (found : h.objects o = some (sparse v)) (r : Realm) :
    Runs D h (arrayMethod r .reverse (.object o) []) (h.set o (written v v))
      (.error (.fault .typeError)) := by
  change run D (ArrayFn.reverse r (.object o)) h _ _
  rw [reverse_eq]
  refine .inl ⟨_,_,initial found r,?_⟩
  change series (reverseAt D o 2) o 0 1 _ _ _
  rw [series]
  refine .inr ⟨_,?_,rfl⟩
  rw [reverse_keys (len := 2) (Ecma262.Index.integerIndex_zero r) (one r)]
  exact .inl ⟨_,_,missing.mpr (absent found),.inl ⟨_,_,
    present.mpr ⟨_,exists_one found,read_one found⟩,.inl ⟨_,_,write_zero found v,
      reject_delete (Heap.get_set h o (written v v))⟩⟩⟩

/-- Omitting both bounds visits zero then one. A false [[Set]] result
cannot undo the preceding lower write. -/
theorem fill_partial (found : h.objects o = some (sparse v)) (r : Realm) (x : Value) :
    Runs D h (arrayMethod r .fill (.object o) [x]) (h.set o (written v x))
      (.error (.fault .typeError)) := by
  change run D (ArrayFn.fill r (.object o) x .undefined .undefined) h _ _
  rw [fill_eq]
  refine .inl ⟨_,_,initial found r,.inl ⟨h,0,?_,.inl ⟨h,2,?_,?_⟩⟩⟩
  · rw [← run_clamped]; exact Runs.done
  · exact ⟨rfl,rfl⟩
  change series (fillAt D o x) o 0 2 _ _ _
  rw [series,series,fill_key (Ecma262.Index.integerIndex_zero r),fill_key (one r)]
  exact .inl ⟨_,_,write_zero found x,.inr ⟨_,reject_set (Heap.get_set h o (written v x)),rfl⟩⟩

theorem copy_delete (found : h.objects o = some (sparse v)) (r : Realm) :
    Runs D h (arrayMethod r .copyWithin (.object o) [.number (.ofInt 1)]) h
      (.error (.fault .typeError)) := by
  change run D (ArrayFn.copyWithin r (.object o) (.number (.ofInt 1)) .undefined .undefined) h _ _
  rw [copyWithin_eq]
  refine .inl ⟨_,_,initial found r,.inl ⟨h,1,?_,.inl ⟨h,0,?_,.inl ⟨h,2,?_,?_⟩⟩⟩⟩
  · rw [← run_clamped]; exact Runs.done
  · rw [← run_clamped]; exact Runs.done
  · exact ⟨rfl,rfl⟩
  change series (copyAt D o 0 1 1) o 0 1 _ _ _
  rw [series]
  refine .inr ⟨_,?_,rfl⟩
  rw [copy_keys (src := 0) (dst := 1) (count := 1) (i := 0) (Ecma262.Index.integerIndex_zero r) (one r)]
  refine transfer_error.mpr (.inr (.inl ⟨_,absent found,?_⟩))
  exact update_error.mpr (.inr ⟨⟨_,saveChange o (sparse v) (false,(sparse v).base),
    found,rfl,.done⟩,rfl⟩)

open StandardConstructors.Array (Contents)
open DestructuringAudit.Fresh (install newLength)
variable {a : ObjectId}

private theorem clone_write {xs : List Value} {c : Cell} {src : Key}
    (state : Contents r.arrayProto 2 xs c) (live : h.objects a = some c)
    (more : xs.length < 2)
    (idx : Index.IntegerIndex r.options.roundUp src (2-xs.length-1))
    (read : method D o (.get src (.object o)) h h (.ok v)) :
    ∃ b, cloneAt D o a 2 xs.length h (h.set a b) (.ok ()) ∧
      Contents r.arrayProto 2 (xs ++ [v]) b := by
  have lt : xs.length < 2^32 - 1 := by omega
  obtain ⟨dst,format⟩ := Number.ToString.total (.ofInt xs.length) decimal
  have keyEq := (DestructuringAudit.Fresh.array_index format).mpr ⟨rfl,lt⟩
  have write := state.ready.definition (TemplateAudit.ecma caller opts host policy) live format v
  have next := state.add v keyEq format
  rw [newLength,ite_eq_left lt,Nat.max_eq_left (by omega)] at next
  refine ⟨_,?_,next⟩
  rw [cloneAt,position idx,followed_success,rendered]
  refine ⟨dst,format,.inl ⟨_,_,read,?_⟩⟩
  dsimp only
  rw [← check_eq]
  exact write.run

private theorem read_hole (found : h.objects o = some (sparse v)) :
    method D o (.get (key "0") (.object o)) h h (.ok .undefined) := by
  refine ⟨_,ordinaryGet o (key "0") (.object o),found,rfl,?_⟩
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  exact .step (.invoke found (body := .done none) rfl .done) .done

/-- The same receiver works with toReversed. Its source hole becomes
an actual writable, enumerable and configurable undefined entry. -/
theorem dense_copy (found : h.objects o = some (sparse v)) (free : h.objects a = none) (r : Realm) :
    ∃ z c, Runs D h (arrayMethod r .toReversed (.object o) []) z (.ok (.object a)) ∧
      z.objects o = some (sparse v) ∧ z.objects a = some c ∧
      Contents r.arrayProto 2 [v,.undefined] c ∧ c.base.own (key "1") = some (data .undefined) := by
  have ne : o ≠ a := by rintro rfl; rw [found] at free; contradiction
  let blank := ArrayInstances.initial r 2 (some r.arrayProto)
  let start := h.set a blank
  have original : start.objects o = some (sparse v) := (Heap.get_other _ _ _ _ ne).trans found
  have state : Contents r.arrayProto 2 [] blank :=
    StandardConstructors.Array.fresh r r.arrayProto (by decide)
  obtain ⟨b,first,next⟩ := clone_write state (Heap.get_set h a blank) (by decide) (one r)
    (read_one (caller := caller) (opts := opts) (host := host) (policy := policy) original)
  have second : (start.set a b).objects o = some (sparse v) :=
    (Heap.get_other _ _ _ _ ne).trans original
  obtain ⟨c,last,final⟩ := clone_write next (Heap.get_set start a b) (by simp) (Ecma262.Index.integerIndex_zero r)
    (read_hole (caller := caller) (opts := opts) (host := host) (policy := policy) second)
  refine ⟨(start.set a b).set a c,c,?_,(Heap.get_other _ _ _ _ ne).trans second,
    Heap.get_set _ _ _,final,final.entries _ 1 (by decide +kernel)⟩
  change run D (ArrayFn.toReversed r (.object o)) h _ _
  rw [toReversed_eq]
  refine .inl ⟨_,_,initial found r,.inl ⟨start,a,?_,?_⟩⟩
  · exact ⟨a,free,rfl,rfl⟩
  · exact series_ok.mpr ⟨rfl,.cons first (.cons last .nil)⟩

example : (List.range 4).map (offset 2 3 4) = [3,2,1,0] := by decide +kernel
example : (List.range 4).map (offset 3 2 4) = [0,1,2,3] := by decide +kernel
example : span 10 6 1 2 = -4 ∧ (span 10 6 1 2).toNat = 0 := by decide +kernel

end Ecma262.Runtime.ArrayMoves.Checks
