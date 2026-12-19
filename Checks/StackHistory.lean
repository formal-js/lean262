import Ecma262.Runtime.StackConstructors.History

namespace Checks.StackHistory
open Ecma262 Ecma262.Runtime Ecma262.Runtime.StackConstructors
open Ecma262.Runtime.StackConstructors.History
open Ecma262.Runtime.RealmStages (accessorCell)
open Ecma262.Runtime.WeakConstructors (enter Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {h final : Heap} {o method dst : ObjectId}
  {mode : Bool} {c : Cell}

theorem names (installed : Record r h mode) (free : h.objects o = none)
    (op : DisposableMethod) (closing : op = .move ∨ op = .dispose) :
    ∃ start after, Runs (ecmaDispatch r) h (construct (r.disposableConstructor mode)) start (.ok o) ∧
      Trace (ecmaDispatch r) mode o start after [] ∧
      Runs (ecmaDispatch r) after (dotted r o (op.name mode)) after (.ok (.boolean false)) ∧
      state mode o after = some false := by
  rcases closing with rfl|rfl <;>
    obtain ⟨made,_,after,_,_,called,trace,result⟩ :=
      overridden (initial := r) (opts := {}) (host := {}) (policy := none)
        installed free (DisposableMethod.name _ mode) <;>
    exact ⟨_,after,made,trace,called,result⟩

private def install (o : ObjectId) (k : Key) (fn : ObjectId) :=
  definePropertyOrThrow o k ⟨.accessor (some (some fn)) (some none),some false,some true⟩

private theorem define_getter (live : h.objects o = some c) (clean : Instances.FreshOrdinary c p)
    (typed : c.typedArray = none) (k : Key) (fn : ObjectId) (r : Realm) :
    Runs (ecmaDispatch r) h (install o k fn) (h.set o (accessorCell c k fn none)) (.ok ()) := by
  refine .step (.invoke live (body := saveChange o c (true,(accessorCell c k fn none).base))
    ?_ (.step (.write live) .done)) .done
  simp only [ecmaDispatch,runtimeDispatch,clean.1,typed,objectDispatch,Option.isSome_none,
    Bool.false_eq_true,ite_false,ordinaryBody,Ordinary.defineOwnProperty,clean.2.2.2.1,
    Descriptor.validate,clean.2.2.1]
  rfl

private theorem get_moving (live : h.objects o = some c) (ordinary : c.flavor = .ordinary)
    (typed : c.typedArray = none) (brand : c.stackSlots mode = some {})
    (getter : c.base.own (.sym (symbol r mode)) = some ⟨.accessor (some method) none,false,true⟩)
    (entry : Entry r h method (.disposable mode .move) (title mode .move) 0 false)
    (fresh : h.objects dst = none) :
    Runs (ecmaDispatch r) h (get o (.sym (symbol r mode)))
      (transfer r mode h o dst c {}) (.ok (.object dst)) := by
  let key := Key.sym (symbol r mode)
  have close : Runs (ecmaDispatch r) h (call (.object method) (.object o) [])
      (transfer r mode h o dst c {}) (.ok (.object dst)) := by
    apply invoked entry (final := transfer r mode (enter h r method) o dst c {})
      (recv := .object o) (args := [])
    simp [action]
    exact (move (h := enter h r method) live brand rfl).mpr ⟨dst,fresh,rfl,rfl⟩
  refine .step (.invoke live (body := ordinaryGet o key (.object o)) ?_ ?_) .done
  · simp [key,ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody]
  refine .step (.invoke live (m := .own key) (body := .done (some ⟨.accessor (some method) none,false,true⟩))
    ?_ .done) close
  simp [key,ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody,getter]

private theorem rejected (live : h.objects o = some c) (brand : c.stackSlots mode = some {})
    (getter : Runs δ h (get o (.sym (symbol r mode))) final (.ok (.object dst)))
    (destination : final.objects dst = some (movedStack r mode [])) :
    Runs δ h (disposableMethod r mode .use (.object o) [.object o]) final
      (.error (.fault .typeError)) := by
  rw [StackConstructors.inspect live,brand]
  change ReferenceRecords.run δ (useResource r mode o (.object o)) h final _
  have failed : DeclarationAudit.lookup δ o (symbol r mode) h final (.error (.fault .typeError)) := by
    refine .inl ⟨final,.object dst,Conventions.method_iff.mp getter,
      .inl ⟨final,_,⟨_,destination,rfl,rfl⟩,?_⟩⟩
    cases mode <;> exact ⟨rfl,rfl⟩
  rw [run_use]
  refine .inr ⟨_,?_,rfl⟩
  cases mode
  · exact .inr ⟨_,failed,rfl⟩
  · exact .inr ⟨_,.inr ⟨_,failed,rfl⟩,rfl⟩

/-- An abrupt use is not evidence that the stack is still pending.
The getter of the resource's disposal symbol is the intrinsic move.
It runs on the very same stack during use(stack), then the resulting
non-callable stack triggers TypeError. The move has already taken effect. -/
theorem getter_moves (installed : Record r h mode) (free : h.objects o = none)
    (next : h.objects dst = none) (apart : dst ≠ o) :
    let δ := ecmaDispatch r
    let created := create h o (r.disposableProto mode) mode
    Runs δ h (construct (r.disposableConstructor mode)) created (.ok o) ∧
    ∃ fn start after, Runs δ created (install o (.sym (symbol r mode)) fn) start (.ok ()) ∧
      Runs δ start (disposableMethod r mode .use (.object o) [.object o]) after
        (.error (.fault .typeError)) ∧
      Trace δ mode o created after [.move] ∧
      state mode o after = some true ∧ state mode dst after = some false := by
  intro δ created
  obtain ⟨getter,_,entry⟩ := installed.methods .move
  let base := cell (r.disposableProto mode) mode
  let key := Key.sym (symbol r mode)
  let changed := accessorCell base key getter none
  let start := created.set o changed
  let after := transfer r mode start o dst changed {}
  obtain ⟨fresh,typed,_,brand,_⟩ := shape (r.disposableProto mode) mode
  have live : created.objects o = some base := Heap.get_set ..
  have defined := define_getter live fresh typed key getter r
  have updated : start.objects o = some changed := Heap.get_set ..
  have kept : changed.stackSlots mode = some {} := by cases mode <;> rfl
  have frame : slots mode o start = slots mode o created := by
    simp only [slots,updated,live,Option.bind_some,kept]; exact brand.symm
  have freeDst : start.objects dst = none :=
    (Heap.get_other _ _ _ _ apart).trans ((unchanged apart).trans next)
  have ne := entry.fresh_ne free
  have preserved : start.objects getter = h.objects getter :=
    (Heap.get_other _ _ _ _ ne).trans (unchanged ne)
  have own : changed.base.own key = some ⟨.accessor (some getter) none,false,true⟩ := by
    simp [changed,accessorCell,Ordinary.put]
  have lookup := get_moving updated fresh.1 typed kept own (entry.after preserved) freeDst
  have ran : Runs δ start (disposableMethod r mode .move (.object o) []) after (.ok (.object dst)) :=
    (move updated kept rfl).mpr ⟨dst,freeDst,rfl,rfl⟩
  obtain ⟨_,target,_⟩ := transfer_shape (h := start) r mode {} apart changed
  have first : Trace δ mode o created start [] := .ambient (.execution defined) frame
  exact ⟨installed.new free [],getter,start,after,defined,rejected updated kept lookup target,
    first.thenDo (.move ran),after_move (observe updated kept) ran,(moved_in updated kept ran).2⟩

end Checks.StackHistory
