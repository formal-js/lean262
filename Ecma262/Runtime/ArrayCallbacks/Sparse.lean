module

public import Ecma262.Runtime.ArrayCallbacks.Calls

@[expose] public section

namespace Ecma262.Runtime.ArrayCallbacks
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {o t fn err : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv cb thisArg v answer : Value} {i n len next : Nat}

open WeakConstructors (Entry enter)
open Flatten (Installed publicCall)
open StandardConstructors.Generic (sized size readOwn asReceiver blank single makeSingle)
open DestructuringAudit.Fresh (data install)
open ArrayInstances (lengthProp)

namespace Sparse

def source : Cell :=
  let c := sized 2 false
  {c with base := c.base.put (key "1") (data (.bigint 42))}

theorem shape :
    source.base.own lengthKey = some (lengthProp 2 false) ∧
    source.base.own (key "0") = none ∧
    source.base.own (key "1") = some (data (.bigint 42)) := by
  simp [source,Ordinary.put,(size 2 false).2.2.1,
    (size 2 false).2.2.2 (key "0") (by decide),
    show lengthKey ≠ key "1" by decide,show key "0" ≠ key "1" by decide]

theorem receive (found : h.objects o = some source) (r : Realm) :
    Runs (ecmaDispatch r) h (ArrayFn.receiver r (.object o)) h (.ok (o,2)) :=
  asReceiver found rfl rfl shape.1 (by decide) r

abbrev Includes (r : Realm) (h : Heap) (fn : ObjectId) :=
  Entry r h fn (.array .includes) (lit "includes") 1 false

theorem zero : Index.Spelling (key "0") 0 :=
  ⟨lit "0",rfl,by rw [digits,dite_eq_left (by decide)];rfl⟩

theorem one : Index.Spelling (key "1") 1 :=
  ⟨lit "1",rfl,by rw [digits,dite_eq_left (by decide)];rfl⟩

theorem keyOne (δ : Dispatch) (h : Heap) : Runs δ h (indexKey 1) h (.ok (key "1")) := by
  change run δ _ _ _ _
  rw [run_name (by decide)]
  exact ⟨rfl,_,rfl,one⟩

theorem first (found : h.objects o = some source) (mode : Mode) :
    probe (ecmaDispatch r) ⟨r,o,cb,thisArg,mode⟩ 0 h h (.ok (.hole (key "0"))) := by
  refine hole.mpr ⟨zero,?_⟩
  refine .step (.invoke found (body := ordinaryHas o (key "0")) rfl ?_) .done
  refine .step (.invoke found (body := .done none) ?_ .done) ?_
  · change some (Program.done (source.base.own (key "0"))) = _
    rw [shape.2.1]
  exact .step (.invoke found (body := .done none) rfl .done) .done

theorem second (found : h.objects o = some source) (r : Realm) :
    Runs (ecmaDispatch r) h (hasProperty o (key "1")) h (.ok true) ∧
    Runs (ecmaDispatch r) h (get o (key "1")) h (.ok (.bigint 42)) := by
  refine ⟨?_,readOwn found rfl rfl shape.2.2⟩
  refine .step (.invoke found (body := ordinaryHas o (key "1")) rfl ?_) .done
  refine .step (.invoke found (body := .done (some (data (.bigint 42)))) ?_ .done) .done
  change some (Program.done (source.base.own (key "1"))) = _
  rw [shape.2.2]

theorem includes (found : h.objects o = some source) (entry : Includes r h fn) :
    Runs (ecmaDispatch r) h (call (.object fn) (.object o)
      [.bigint 42,.number (.ofInt 1),.object o]) h (.ok (.boolean true)) := by
  let inside := enter h r fn
  have run : Runs (ecmaDispatch r) inside
      (ArrayFn.includes r (.object o) (.bigint 42) (.number (.ofInt 1))) inside (.ok (.boolean true)) := by
    apply Runs.bind_normal (receive (h := inside) found r)
    have start : Runs (ecmaDispatch r) inside (ArrayFn.clamped r (.number (.ofInt 1)) 2)
        inside (.ok 1) := .done
    simp only [show (2 : Nat) ≠ 0 by decide,ite_false,Bind.bind]
    apply Runs.bind_normal start
    simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
    rw [show List.range' 1 ((2 - 1 + 1 - 1) / 1) = [1] from rfl]
    simp only [List.forIn_cons,Bind.bind,Program.bind_assoc]
    apply Runs.bind_normal (keyOne _ _)
    apply Runs.bind_normal (second (h := inside) found r).2
    exact .done
  apply entry.call_iff.mpr
  exact withContext_restores _ h inside _ _ _ (run.expose_normal r)

def action (r : Realm) (o fn : ObjectId) (mode : Mode) : Visit :=
  ⟨r,o,.object fn,.object o,mode⟩

theorem last (found : h.objects o = some source) (entry : Includes r h fn) (mode : Mode) :
    probe (ecmaDispatch r) (action r o fn mode) 1 h h
      (.ok (.hit (key "1") (.bigint 42) (.boolean true))) :=
  hit.mpr ⟨one,_,_,(second found r).1,(second found r).2,includes found entry⟩

def reports : List Report :=
  [.hole (key "0"),.hit (key "1") (.bigint 42) (.boolean true)]

def mapped (r : Realm) := install (blank r 2) 2 1 (key "1") (.boolean true)
def filtered (r : Realm) := single r 0 (.bigint 42)

theorem map_write (h : Heap) (r : Realm) (t : ObjectId) :
    Runs (ecmaDispatch r) (h.set t (blank r 2))
      (createDataPropertyOrThrow t (key "1") (.boolean true))
      ((h.set t (blank r 2)).set t (mapped r)) (.ok ()) := by
  have state := StandardConstructors.Array.fresh r r.arrayProto (n := 2) (by decide)
  obtain ⟨s,repr⟩ := Number.ToString.total (Number.ofInt (1 : Nat)) decimal
  have idx := (DestructuringAudit.Fresh.array_index repr).mpr ⟨rfl,by decide⟩
  have eq := ArrayInstances.index_unique idx (by decide +kernel : Ordinary.arrayIndex (key "1") = some 1)
  unfold mapped
  rw [← eq]
  exact (state.ready.definition (TemplateAudit.ecma _ _ _ _) (Heap.get_set h t (blank r 2))
    repr (.boolean true)).run

def project (compact : Bool) : Method := if compact then .filter else .map
def length (compact : Bool) := if compact then 0 else 2
def mode (compact : Bool) (t : ObjectId) : Mode := if compact then .filter t else .map t
def result (r : Realm) (compact : Bool) := if compact then filtered r else mapped r
def after (r : Realm) (h : Heap) (t : ObjectId) (compact : Bool) :=
  (h.set t (blank r (length compact))).set t (result r compact)

theorem species (found : h.objects o = some source) (free : h.objects t = none)
    (r : Realm) (compact : Bool) :
    resultMode (ecmaDispatch r) r o 2 (project compact) h
      (h.set t (blank r (length compact))) (.ok (mode compact t)) := by
  have notArray : Runs (ecmaDispatch r) h (isArray (.object o)) h (.ok false) :=
    .step (.invoke found (body := .done false) rfl .done) .done
  have fresh : ArrayPublic.species (ecmaDispatch r) r o (length compact)
      h (h.set t (blank r (length compact))) (.ok t) := by
    rw [← ArrayPublic.run_species]
    unfold run
    apply Runs.bind_normal notArray
    cases compact <;> exact .step (.alloc free) .done
  cases compact <;> exact .inl ⟨_,_,fresh,rfl,rfl⟩

theorem store (r : Realm) (h : Heap) (t : ObjectId) (compact : Bool) :
    write (ecmaDispatch r) (action r o fn (mode compact t)) 0
      (.hit (key "1") (.bigint 42) (.boolean true))
      (h.set t (blank r (length compact))) (after r h t compact) (.ok ()) := by
  cases compact
  · exact map_write h r t
  · exact (compacted (t := t) rfl rfl).mpr ⟨_,zero,(makeSingle (caller := r)
      (opts := {}) (host := {}) (policy := none) r h t (.bigint 42) (n := 0) (by decide)).1⟩

theorem trail (found : h.objects o = some source) (entry : Includes r h fn)
    (free : h.objects t = none) (compact : Bool) :
    Prefix (ecmaDispatch r) (action r o fn (mode compact t)) 0 0
      (h.set t (blank r (length compact))) reports (after r h t compact) := by
  have ne : o ≠ t := by rintro rfl;rw [found] at free; contradiction
  have atSource := (Heap.get_other h t o (blank r (length compact)) ne).trans found
  have callback := entry.after (Heap.get_other h t fn (blank r (length compact)) (entry.fresh_ne free))
  refine .cons (first atSource _) ⟨rfl,rfl⟩ rfl (.cons (last atSource callback _) (store r h t compact) ?_ .nil)
  cases compact <;> rfl

/-- Borrow the installed includes callback with the source as thisArg.
The sparse map and dense filter run on the same non-Array receiver with
a non-writable length, but write different values at different keys. -/
theorem project_call (ins : Installed r h) (found : h.objects o = some source)
    (entry : Includes r h fn) (free : h.objects t = none) (compact : Bool) :
    Runs (ecmaDispatch r) h
      (publicCall r (project compact).label (.object o) [.object fn,.object o])
      (after r h t compact) (.ok (.object t)) := by
  refine ok ins (fun active => ?_) rfl
  let inside := enter h r active
  have called : Includes r inside fn := entry.after rfl
  refine start (receive (h := inside) found r) (callback called)
    (species (h := inside) found free r compact) ?_
  apply scan_ok.mpr
  exact .inl ⟨reports,rfl,trail (h := inside) found called free compact,by cases compact <;> rfl⟩

theorem properties (r : Realm) :
    (mapped r).base.own lengthKey = some (lengthProp 2 true) ∧
    (mapped r).base.own (key "0") = none ∧
    (mapped r).base.own (key "1") = some (data (.boolean true)) ∧
    (filtered r).base.own lengthKey = some (lengthProp 1 true) ∧
    (filtered r).base.own (key "0") = some (data (.bigint 42)) ∧
    (filtered r).base.own (key "1") = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Sparse
end Ecma262.Runtime.ArrayCallbacks
