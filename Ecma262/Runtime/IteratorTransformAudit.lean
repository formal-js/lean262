module

public import Ecma262.Runtime.IteratorTransformAudit.Close

@[expose] public section

namespace Ecma262.Runtime.IteratorTransformAudit
open ReferenceRecords
open IteratorConstructors (Installed Linked catalog named)
open WeakConstructors (enter)
open ArrayFrom (guarded_ok)
open DestructuringAudit (cleanup)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Op where
  | concat
  | via (t : Transform)

def Op.name : Op → JSString
  | .concat => lit "concat"
  | .via .map => lit "map"
  | .via .filter => lit "filter"
  | .via .flatMap => lit "flatMap"

def Op.method : Op → IteratorLazyMethod
  | .concat => .concat
  | .via t => t.op

def Op.member : Op → IteratorConstructors.Method
  | .concat => named .constructor (lit "concat") 0 (.lazy .concat)
  | .via t => named .iterator (Op.via t).name 1 (.lazy t.op)

theorem Op.listed (op : Op) (r : Realm) : op.member ∈ catalog r := by
  rcases op with _|(_|_|_) <;> simp [member,catalog,name,Transform.op]

def setup (δ : Dispatch) (r : Realm) (recv : Value) (args : List Value) :
    Op → Effect LazyState
  | .concat => concat δ r args
  | .via t => prepare δ r t recv (argument args 0)

def make (δ : Dispatch) (r : Realm) (op : Op) (recv : Value) (args : List Value) : Effect Value :=
  followed (setup δ r recv args op) fun s => suspend r (.lazy s)

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {id obj fn : ObjectId} {args : List Value}
    {recv cb next : Value} {op : Op} {δ : Dispatch} {t : Transform}
    {out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem run_setup (op : Op) :
    run δ (LazyFn.prepare r op.method recv args) = setup δ r recv args op := by
  cases op
  · exact run_concat
  · exact run_prepare _

theorem public_iff (live : Installed r h) (link : Linked r h op.member fn) :
    Runs dispatch h (publicCall r op.member recv args) final out ↔
      ArrayPublic.observe r fn (make dispatch r op recv args) h final out := by
  have tag : op.member.code = .lazy op.method := by cases op <;> rfl
  exact installed live link tag (run_setup op)

theorem all_methods (live : Installed r h) (op : Op) :
    ∃ fn, Linked r h op.member fn ∧ ∀ recv args final out,
      Runs dispatch h (publicCall r op.member recv args) final out ↔
        ArrayPublic.observe r fn (make dispatch r op recv args) h final out := by
  obtain ⟨fn,link⟩ := live.methods _ (op.listed _)
  exact ⟨fn,link,fun _ _ _ _ => public_iff live link⟩

theorem starting (t : Transform) (it : IteratorRecord) (cb : Value) :
    (start it cb t).openIterators = [it] := by cases t <;> rfl

/-- The temporary iterator record has undefined next. TypeError allocation
must precede the return getter and survive any throw from that getter. -/
theorem invalid_callback (live : Installed r h) (link : Linked r h (.via t : Op).member fn)
    (bad : slot Cell.callable cb (enter h r fn) (enter h r fn) (.ok false))
    (fresh : h.objects id = none)
    (closed : cleanup dispatch ⟨obj,.undefined,false⟩
      ((enter h r fn).set id (errorCell (r.errorProto (.native .typeError)))) final answer) :
    Runs dispatch h (publicCall r (.via t : Op).member (.object obj) [cb])
      {final with contexts := h.contexts} (.error (.thrown (.object id))) := by
  rw [public_iff (op := .via t) live link]
  have failed : check cb (enter h r fn) (enter h r fn) (.error (.fault .typeError)) :=
    .inl ⟨_,false,bad,rfl,rfl⟩
  refine ⟨final,final,.thrown (.object id),.inr ⟨_,?_,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  exact .inl ⟨_,obj,⟨rfl,rfl⟩,.inr ⟨_,guarded_fault failed (o := id) fresh closed,rfl⟩⟩

/-- No callability requirement on next at creation. Its current value
is captured verbatim, and invocation waits for the first resumption. -/
theorem created (live : Installed r h) (link : Linked r h (.via t : Op).member fn)
    (valid : slot Cell.callable cb (enter h r fn) (enter h r fn) (.ok true))
    (lookup : method dispatch obj (.get (key "next") (.object obj))
      (enter h r fn) mid (.ok next)) (fresh : mid.objects id = none) :
    Runs dispatch h (publicCall r (.via t : Op).member (.object obj) [cb])
      {mid.set id (IteratorConstructors.helper r mid
        (.lazy (start ⟨obj,next,false⟩ cb t))) with contexts := h.contexts} (.ok (.object id)) := by
  rw [public_iff (op := .via t) live link]
  have checked : check cb (enter h r fn) (enter h r fn) (.ok ()) :=
    .inl ⟨_,true,valid,rfl,rfl⟩
  refine ⟨_,.inl ⟨mid,start ⟨obj,next,false⟩ cb t,?_,id,fresh,rfl,rfl⟩,rfl⟩
  exact .inl ⟨_,obj,⟨rfl,rfl⟩,.inl ⟨_,(),guarded_ok.mpr checked,
    .inl ⟨_,⟨obj,next,false⟩,.inl ⟨_,next,lookup,rfl,rfl⟩,rfl,rfl⟩⟩⟩

theorem concat_created (live : Installed r h) (link : Linked r h Op.concat.member fn)
    {saved : List LazyIterable}
    (ready : captures dispatch r args (enter h r fn) mid (.ok saved))
    (fresh : mid.objects id = none) :
    Runs dispatch h (publicCall r Op.concat.member recv args)
      {mid.set id (IteratorConstructors.helper r mid (.lazy (.concat saved none)))
        with contexts := h.contexts} (.ok (.object id)) := by
  rw [public_iff (op := .concat) live link]
  exact ⟨_,.inl ⟨mid,.concat saved none,.inl ⟨_,saved,ready,rfl,rfl⟩,id,fresh,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.IteratorTransformAudit
