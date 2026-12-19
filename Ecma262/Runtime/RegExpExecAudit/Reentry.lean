module

public import Ecma262.Runtime.RegExpExecAudit.LastIndex
public import Ecma262.Runtime.RegExpMatchAllAudit.Pop

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 245000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open PromiseAudit (Code entered active)
open RegExpMatchAllAudit.Reentry (matcher reduced popped)
open RegExpPublic (Installed Link)

namespace Reentry
variable {getter yes : ObjectId}

def firstRead (h : Heap) (obj getter fn yes : ObjectId) : Heap :=
  popped h obj (matcher getter fn yes) (key "1") 1

def secondRead (h : Heap) (obj getter fn yes : ObjectId) : Heap :=
  popped (firstRead h obj getter fn yes) obj (reduced getter fn yes) (key "0") 0

/-- A borrowed RegExp.prototype.test on an ordinary *non-RegExp*. The
getter for exec is Array.prototype.pop. Its first return value is the
test method itself. The nested invocation pops a function returning
null, so the nested test returns false. The outer invocation must now
reject that Boolean, preserving both length changes and deletions. -/
structure Scene (r : Realm) (h : Heap) (obj getter fn yes : ObjectId) : Prop where
  target : h.objects obj = some (matcher getter fn yes)
  read : Code r h getter (.array .pop)
  test : Code r h fn (.regExpMethod .test)
  constant : Code r h yes (.promiseClosure (.thunk .null false))

theorem Scene.push (ok : Scene r h obj getter fn yes) (x : ObjectId) :
    Scene r (entered r x h) obj getter fn yes :=
  ⟨ok.target,⟨ok.read.live⟩,⟨ok.test.live⟩,⟨ok.constant.live⟩⟩

private theorem same {i : ObjectId} (other : i ≠ obj) :
    (firstRead h obj getter fn yes).objects i = h.objects i ∧
    (secondRead h obj getter fn yes).objects i = h.objects i := by
  simp only [secondRead,firstRead,popped,Heap.get_other _ _ _ _ other,and_self]

theorem Scene.retained (ok : Scene r h obj getter fn yes) {i : ObjectId} {code : Builtin}
    (entry : Code r h i code) :
    Code r (firstRead h obj getter fn yes) i code ∧ Code r (secondRead h obj getter fn yes) i code := by
  obtain ⟨_,live,flavor,props⟩ := entry.live
  have ne : i ≠ obj := by
    rintro rfl
    cases live.symm.trans ok.target
    contradiction
  exact ⟨⟨_,(same ne).1.trans live,flavor,props⟩,⟨_,(same ne).2.trans live,flavor,props⟩⟩

theorem Scene.nested (ok : Scene r h obj getter fn yes) (s : JSString) :
    Runs dispatch (firstRead h obj getter fn yes) (call (.object fn) (.object obj) [.string s])
      (secondRead h obj getter fn yes) (.ok (.boolean false)) := by
  have entry := (ok.retained ok.test).1
  rw [public_iff (op := .test) entry]
  let start := entered r fn h
  let mid := secondRead start obj getter fn yes
  have access := ((ok.push fn).retained (ok.push fn).read).1
  have popped := RegExpMatchAllAudit.Reentry.second (initial := initial) (opts := opts)
    (host := host) (policy := policy) (obj := obj) (bound := fn) (constant := yes)
    access (Heap.get_set ..)
  have nullCode : Code r mid yes (.promiseClosure (.thunk .null false)) :=
    ((ok.push fn).retained (ok.push fn).constant).2
  have null : Runs dispatch mid (call (.object yes) (.object obj) [.string s]) mid (.ok .null) := by
    rw [nullCode.call_iff,active,GlobalAudit.restored]
    exact ⟨entered r yes mid,Runs.expose_normal _ .done,rfl⟩
  obtain ⟨_,found,_,_,callable⟩ := nullCode.live
  refine ⟨mid,(test_string (s := s)).mpr (.inl ⟨mid,none,?_,rfl,rfl⟩),rfl⟩
  unfold execute
  refine .inl ⟨mid,_,popped,?_⟩
  simp only [callable_at found,callable,ite_true,←run_call]
  exact .inl ⟨_,.null,null,rfl,rfl⟩

theorem Scene.outer (ok : Scene r h obj getter fn yes) (s : JSString) :
    execute dispatch r obj s h (secondRead h obj getter fn yes) (.error (.fault .typeError)) := by
  have popped := RegExpMatchAllAudit.Reentry.first (initial := initial) (opts := opts)
    (host := host) (policy := policy) ok.read ok.target
  obtain ⟨_,found,_,_,callable⟩ := (ok.retained ok.test).1.live
  unfold execute
  refine .inl ⟨firstRead h obj getter fn yes,_,popped,?_⟩
  simp only [callable_at found,callable,ite_true,←run_call]
  exact .inl ⟨_,.boolean false,ok.nested s,rfl,rfl⟩

def back (h : Heap) (stack : ContextStack) : Heap := {h with contexts := stack}

theorem restore (h : Heap) (i : ObjectId) (c : Cell) (stack : ContextStack) :
    back (h.set i c) stack = (back h stack).set i c := rfl

theorem restorePopped (h : Heap) (stack : ContextStack) (o : ObjectId) (c : Cell)
    (k : Key) (n : Nat) : back (popped h o c k n) stack = popped (back h stack) o c k n := by
  rw [popped,restore,restore,popped]

theorem Scene.public_error (ok : Scene r h obj getter fn yes) (s : JSString)
    (free : h.objects id = none) :
    let after := secondRead h obj getter fn yes
    let failed := after.set id (errorCell (r.errorProto (.native .typeError)))
    Runs dispatch h (call (.object fn) (.object obj) [.string s]) failed (.error (.thrown (.object id))) ∧
      failed.objects obj = some (RegExpMatchAllAudit.Reentry.shrunk (reduced getter fn yes) (key "0") 0) ∧
      failed.objects id = some (errorCell (r.errorProto (.native .typeError))) := by
  intro after failed
  have ne : id ≠ obj := by rintro rfl; rw [ok.target] at free; contradiction
  refine ⟨?_,(Heap.get_other _ _ _ _ ne.symm).trans (Heap.get_set ..),Heap.get_set ..⟩
  rw [public_iff (op := .test) ok.test]
  let mid := secondRead (entered r fn h) obj getter fn yes
  have unused : mid.objects id = none := (same (h := entered r fn h) ne).2.trans free
  have raw : effect dispatch r .test (.object obj) (.string s)
      (entered r fn h) mid (.error (.fault .typeError)) :=
    (test_string (s := s)).mpr (.inr ⟨_,(ok.push fn).outer s,rfl⟩)
  let e := errorCell (r.errorProto (.native .typeError))
  refine ⟨mid,mid.set id e,.fault .typeError,raw,⟨id,unused,rfl,rfl⟩,?_⟩
  change failed = back (mid.set id e) h.contexts
  simp only [restore,mid,secondRead,firstRead,restorePopped]
  rfl

end Reentry
end Ecma262.Runtime.RegExpExecAudit
