module

public import Ecma262.Runtime.StandardConstructors.Generic.Complete

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors.Generic
open StandardObjects ArrayFn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

variable {r caller : Realm} {h final : Heap} {o fresh cb methodId : ObjectId} {fn c : Cell}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
  {n : Nat} {w : Bool}


variable {err : ObjectId}

/-- Even when removing no elements, splice allocates its result array
and writes that array's length before Set on the ordinary receiver. -/
theorem frozen_splice (r : Realm) (found : h.objects o = some (sized 0 false))
    (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h
      (arrayMethod r .splice (.object o) []) (emptyCopy r h fresh) (.error (.fault .typeError)) := by
  have ne : o ≠ fresh := by rintro rfl;rw [found] at free; contradiction
  have kept : (emptyCopy r h fresh).objects o = some (sized 0 false) := by
    simp [emptyCopy,Heap.set,ne,found]
  let d := ecmaDispatch caller opts host policy
  have built := newViaSpecies (caller := caller) (opts := opts) (host := host) (policy := policy)
    found rfl rfl free r
  have last : Runs d (emptyCopy r h fresh) (setLength o 0)
      (emptyCopy r h fresh) (.error (.fault .typeError)) :=
    frozenLength kept rfl rfl (size 0 false).2.2.1 0
  apply Runs.bind_normal (asReceiver found rfl rfl (size 0 false).2.2.1 (by decide) r)
  simp only [copySparse,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  exact Runs.bind_normal (k := fun obj => Program.bind (setLength obj 0)
      (fun _ => Program.bind (setLength o 0) (fun _ => .done (Value.object obj))))
    built (Runs.bind_normal (copyLength ..) (Runs.bind_abrupt last))

inductive Edit where
  | add (front : Bool) (v : Value)
  | drop (front : Bool)
  | splice

def Edit.op : Edit → ArrayMethod
  | .add front _ => addOp front
  | .drop front => dropOp front
  | .splice => .splice

def Edit.args : Edit → List Value
  | .add _ v => [v]
  | .drop _ | .splice => []

def Edit.beforeThrow (r : Realm) (h : Heap) (o fresh : ObjectId) : Edit → Heap
  | .add _ v => h.set o (indexed false v)
  | .drop _ => h
  | .splice => emptyCopy r h fresh

theorem readOnly_body (r : Realm) (edit : Edit) (found : h.objects o = some (sized 0 false))
    (free : h.objects fresh = none) :
    Runs (ecmaDispatch caller opts host policy) h
      (arrayMethod r edit.op (.object o) edit.args)
      (edit.beforeThrow r h o fresh) (.error (.fault .typeError)) := by
  cases edit with
  | add front v => exact frozen_insert r front found v
  | drop front => exact frozen_drop r front found
  | splice => exact frozen_splice r found free

def typeErrorCell (r : Realm) := errorCell (r.errorProto (.native .typeError))

/-- The five public calls expose an allocated TypeError object, restore
the caller's contexts, and preserve the writes shown in beforeThrow. -/
theorem readOnly_call (edit : Edit) (found : h.objects o = some (sized 0 false))
    (free : h.objects fresh = none) (space : h.objects err = none) (apart : err ≠ fresh)
    (method : h.objects methodId = some c) (owner : c.realm = some r)
    (code : c.flavor = .builtin (.array edit.op)) (callable : c.callable = true) :
    Runs (ecmaDispatch caller opts host policy) h
      (call (.object methodId) (.object o) edit.args)
      ((edit.beforeThrow r h o fresh).set err (typeErrorCell r))
      (.error (.thrown (.object err))) := by
  let current : ExecutionContext := {realm := r,function := some methodId}
  have diff : err ≠ o := by rintro rfl; rw [found] at space; contradiction
  have room : (edit.beforeThrow r (pushed r h methodId) o fresh).objects err = none := by
    cases edit <;> simp [Edit.beforeThrow,pushed,emptyCopy,Heap.set,space,diff,apart]
  have run := readOnly_body (caller := caller) (opts := opts) (host := host) (policy := policy)
    (h := pushed r h methodId) r edit found free
  refine .step (.read method) ?_
  simp only [Program.bind,callable,ite_true]
  apply (StringInstances.invoke_iff method (p := withContext current (exposeThrow r
    (builtinCall r methodId (.array edit.op) (.object o) edit.args opts))) ?_).mpr
  · have done := withContext_restores _ h _ current _ _ (run.expose_fault r room)
    cases edit <;> exact done
  · simp [ecmaDispatch,runtimeDispatch,code,builtinBody,owner,current]


end Ecma262.Runtime.StandardConstructors.Generic
