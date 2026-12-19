module

public import Ecma262.Runtime.StackConstructors.History.Trace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StackConstructors.History
open StandardObjects
open WeakConstructors (enter Entry)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {mode : Bool} {o fn : ObjectId}
  {c : Cell} {name : JSString}

def dotted (r : Realm) (o : ObjectId) (name : JSString) : Program Value := do
  let ref := Operand.ref (evaluatePropertyAccessWithIdentifierKey (.object o) name true)
  evaluateCall (← getValue r ref) ref (.done []) false

private theorem read_property (found : h.objects o = some c)
    (ordinary : c.flavor = .ordinary) (typed : c.typedArray = none)
    (prop : c.base.own (.str name) = some (Attributes.data {} (.object fn))) :
    Runs (ecmaDispatch initial opts host policy) h
      (getValue r (.ref (evaluatePropertyAccessWithIdentifierKey (.object o) name true))) h
      (.ok (.object fn)) := by
  refine .step (.invoke found (h' := h) (result := .ok (.object fn)) (body := ordinaryGet o (.str name) (.object o)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody]
  refine .step (.invoke found (body := .done (some (Attributes.data {} (.object fn))))
    ?_ .done) .done
  simp [ecmaDispatch,runtimeDispatch,objectDispatch,ordinary,typed,ordinaryBody,prop]

private theorem call_getter (found : h.objects o = some c) (brand : c.stackSlots mode = some {})
    (entry : Entry r h fn (.disposable mode .disposed) (title mode .disposed) 0 false)
    (name : JSString) :
    Runs (ecmaDispatch initial opts host policy) h
      (evaluateCall (.object fn)
        (.ref (evaluatePropertyAccessWithIdentifierKey (.object o) name true)) (.done []) false)
      h (.ok (.boolean false)) := by
  obtain ⟨getter,seen,_,_,callable,_⟩ := entry.live
  refine .step (.read seen) ?_
  simp only [Program.bind,callable]
  apply invoked (op := .disposed) entry (final := enter h r fn)
    (recv := .object o) (args := [])
  simp [action]
  exact (disposed (h := enter h r fn) found brand).mpr ⟨rfl,rfl⟩

/-- Looking up a method by spelling does not identify a closing
operation. Define an own data property holding the built-in disposed
getter. A subsequent dotted call uses the right receiver and returns
false, yet the stack is still pending. No arbitrary host hook is needed. -/
theorem overridden (installed : Record r h mode) (free : h.objects o = none) (name : JSString) :
    let δ := ecmaDispatch initial opts host policy
    let start := create h o (r.disposableProto mode) mode
    Runs δ h (construct (r.disposableConstructor mode)) start (.ok o) ∧
    ∃ getter after,
      own h (r.disposableProto mode) (key "disposed") =
        some ⟨.accessor (some getter) none,false,true⟩ ∧
      Runs δ start (createNonEnumerableDataPropertyOrThrow o (.str name) (.object getter)) after (.ok ()) ∧
      Runs δ after (dotted r o name) after (.ok (.boolean false)) ∧
      Trace δ mode o start after [] ∧ state mode o after = some false := by
  intro δ start
  obtain ⟨getter,desc,entry⟩ := installed.methods .disposed
  let k := Key.str name
  let base := cell (r.disposableProto mode) mode
  let ownCell := RealmStages.data base k (.object getter)
  let after := start.set o ownCell
  have live : start.objects o = some base := Heap.get_set ..
  obtain ⟨fresh,typed,_,brand,_⟩ := shape (r.disposableProto mode) mode
  have write := ErrorFamilies.add (name := k) (RegExpInstances.ecma initial opts host policy)
    live fresh.1 typed fresh.2.2.1 (fresh.2.2.2.1 k) (.object getter)
  rw [←ErrorFamilies.run_put] at write
  have present : after.objects o = some ownCell := Heap.get_set ..
  have kept : ownCell.stackSlots mode = some {} := by cases mode <;> rfl
  have apart := entry.fresh_ne free
  have same : after.objects getter = h.objects getter :=
    (Heap.get_other _ _ _ _ apart).trans (unchanged apart)
  have trace : Trace δ mode o start after [] :=
    .ambient (.execution write) (by simp only [slots,live,present,Option.bind_some,kept]; exact brand.symm)
  refine ⟨installed.new free [],getter,after,desc,write,?_,trace,observe present kept⟩
  have lookup : ownCell.base.own (.str name) = some (Attributes.data {} (.object getter)) := by
    simp [ownCell,k,RealmStages.data,Ordinary.put,Attributes.data]
  exact Runs.bind_normal (read_property present fresh.1 typed lookup)
    (call_getter present kept (entry.after same) name)

end Ecma262.Runtime.StackConstructors.History
