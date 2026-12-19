module

public import Ecma262.Runtime.ErrorAudit.Mutation

@[expose] public section

namespace Ecma262.Runtime.ErrorAudit
open ReferenceRecords
open WeakConstructors (enter)
open ErrorFamilies (property initialization cause message errors)
open CollectionAbrupt (Published)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h mid final : Heap} {o fn p : ObjectId} {c : Cell}
    {args : List Value} {δ : Dispatch} {k : ErrorKind} {v : Value} {e : Abrupt}
local notation "dispatch" => ecmaDispatch initial opts host policy

open RealmStages (data)
open StandardObjects (Attributes)
open RegExpInstances (OrdinaryMethods)
open ErrorFamilies (add)

def withMessage (p : ObjectId) (m : JSString) := data (errorCell p) (key "message") (.string m)

theorem set_message (ordinary : OrdinaryMethods δ) (seen : h.objects o = some (errorCell p))
    (m : JSString) :
    message δ r o (.string m) h (h.set o (withMessage p m)) (.ok ()) :=
  .inl ⟨h,m,⟨rfl,rfl⟩,add ordinary seen rfl rfl rfl rfl _⟩

def suppressed (p : ObjectId) (m : JSString) (x y : Value) :=
  data (data (withMessage p m) (key "error") x) (key "suppressed") y

/-- The fourth argument is never inspected, even if it has a throwing
cause getter. The constructor creates error before suppressed, including
when the two values are undefined or identical. -/
theorem suppressed_fields (ins : Installed r h) (fresh : h.objects o = none)
    (m : JSString) (x y : Value) (tail : List Value) :
    let c := suppressed (r.errorProto .suppressed) m x y
    ∃ z, Runs dispatch h (construct (r.errorConstructor .suppressed)
          (x :: y :: .string m :: tail)) z (.ok o) ∧ z.objects o = some c ∧
      c.base.order = [key "message",key "error",key "suppressed"] ∧
      c.base.own (key "message") = some (Attributes.data {} (.string m)) ∧
      c.base.own (key "error") = some (Attributes.data {} x) ∧
      c.base.own (key "suppressed") = some (Attributes.data {} y) ∧
      c.base.own (key "cause") = none ∧ c.hasErrorData = true := by
  intro c
  have ordinary : OrdinaryMethods dispatch := RegExpInstances.ecma initial opts host policy
  let p := r.errorProto .suppressed
  let a := newborn h r .suppressed o
  let b := a.set o (withMessage p m)
  let d := b.set o (data (withMessage p m) (key "error") x)
  refine ⟨{d.set o c with contexts := h.contexts},?_,Heap.get_set ..,rfl,rfl,rfl,rfl,rfl,rfl⟩
  apply (ins.family .suppressed).make (f := d.set o c) fresh
  exact .inl ⟨b,(),set_message ordinary (Heap.get_set ..) m,
    .inl ⟨d,(),add ordinary (Heap.get_set ..) rfl rfl rfl rfl x,
      add ordinary (Heap.get_set ..) rfl rfl rfl rfl y⟩⟩

namespace Mutation
open ArrayFolds.Sparse (Pop)
open ArrayInstances (lengthProp)
variable {owner : Realm} {cb q parent : ObjectId}

def options (p : ObjectId) (v : Value) : Cell :=
  {base := ((Ordinary.create (some p)).put lengthKey (lengthProp 1 true)).put
    (key "0") ⟨.data v true,true,true⟩}

def getterBase (cb : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (key "cause") ⟨.accessor (some cb) none,true,true⟩}

theorem inherited (found : h.objects q = some (options parent v))
    (proto : h.objects parent = some (getterBase cb)) (live : Pop owner h cb) :
    method dispatch q (.has (key "cause")) h h (.ok true) ∧
    method dispatch q (.get (key "cause") (.object q)) h
      (returned owner h q cb (options parent v) (key "0") 0) (.ok v) := by
  have absent : Runs dispatch h (invoke q (.own (key "cause"))) h (.ok none) :=
    .step (.invoke found (body := .done none) rfl .done) .done
  have up : Runs dispatch h (invoke q .getProto) h (.ok (some parent)) :=
    .step (.invoke found (body := .done (some parent)) rfl .done) .done
  have present : Runs dispatch h (invoke parent (.own (key "cause"))) h
      (.ok (some ⟨.accessor (some cb) none,true,true⟩)) :=
    .step (.invoke proto (body := .done _) rfl .done) .done
  constructor
  · refine ⟨_,ordinaryHas q (key "cause"),found,rfl,?_⟩
    have no : Runs dispatch h (hasOwnProperty q (key "cause")) h (.ok false) :=
      Runs.bind_normal absent .done
    have yes : Runs dispatch h (hasOwnProperty parent (key "cause")) h (.ok true) :=
      Runs.bind_normal present .done
    apply Runs.bind_normal no
    apply Runs.bind_normal up
    exact .step (.invoke proto (body := ordinaryHas parent (key "cause"))
      rfl (Runs.bind_normal yes .done)) .done
  · refine ⟨_,ordinaryGet q (key "cause") (.object q),found,rfl,?_⟩
    apply Runs.bind_normal absent
    apply Runs.bind_normal up
    refine .step (.invoke proto (body := ordinaryGet parent (key "cause") (.object q))
      rfl ?_) .done
    apply Runs.bind_normal present
    change Runs dispatch h (call (.object cb) (.object q) []) _ _
    rw [live.call_iff,WeakConstructors.wrap,GlobalAudit.restored]
    have info : Top (options parent v) (key "0") 0 v :=
      ⟨rfl,rfl,rfl,by decide,by decide +kernel,rfl,rfl⟩
    exact ⟨_,BufferConstructors.exposed_ok.mpr (pop (h := enter h owner cb) found info),rfl⟩

/-- An inherited cause must call the accessor with the original options
object as receiver. A present but undefined value still creates an own
property. HasProperty itself leaves the getter's input untouched. -/
theorem native_cause (ins : Installed r h) (fresh : h.objects o = none)
    (simple : k ≠ .aggregate ∧ k ≠ .suppressed)
    (found : h.objects q = some (options parent v)) (proto : h.objects parent = some (getterBase cb))
    (live : Pop owner h cb) (m : JSString) (rest : List Value) :
    let c := data (withMessage (r.errorProto k) m) (key "cause") v
    ∃ z, Runs dispatch h (construct (r.errorConstructor k)
      (.string m :: .object q :: rest)) z (.ok o) ∧
      z.objects o = some c ∧ z.objects q = some (changed (options parent v) (key "0") 0) ∧
      c.base.order = [key "message",key "cause"] ∧
      c.base.own (key "message") = some (Attributes.data {} (.string m)) ∧
      c.base.own (key "cause") = some (Attributes.data {} v) ∧ c.hasErrorData = true ∧
      c.base.prototype = some (r.errorProto k) := by
  intro c
  let a := newborn h r k o
  let b := a.set o (withMessage (r.errorProto k) m)
  let t := returned owner b q cb (options parent v) (key "0") 0
  have clear {obj : ObjectId} {d : Cell} (seen : h.objects obj = some d) : obj ≠ o := by
    rintro rfl; rw [seen] at fresh; cases fresh
  have remains (obj : ObjectId) (diff : obj ≠ o) : b.objects obj = h.objects obj := by
    unfold b a newborn
    rw [Heap.get_other _ _ _ _ diff,Heap.get_other _ _ _ _ diff]
    rfl
  have same : t.objects o = some (withMessage (r.errorProto k) m) :=
    (other (Ne.symm (clear found))).trans (Heap.get_set ..)
  have ordinary : OrdinaryMethods dispatch := RegExpInstances.ecma initial opts host policy
  have access := inherited (initial := initial) (opts := opts) (host := host) (policy := policy)
    ((remains _ (clear found)).trans found) ((remains _ (clear proto)).trans proto)
    (live.after (remains _ (live.fresh_ne fresh)))
  have step : cause dispatch o (.object q) b (t.set o c) (.ok ()) :=
    .inl ⟨b,true,access.1,.inl ⟨t,v,access.2,add ordinary same rfl rfl rfl rfl v⟩⟩
  refine ⟨{t.set o c with contexts := h.contexts},?_,Heap.get_set ..,
    (Heap.get_other _ _ _ _ (clear found)).trans (Heap.get_set ..),rfl,rfl,rfl,rfl,rfl⟩
  apply (ins.family k).make (f := t.set o c) fresh
  have set : message dispatch r o (.string m) a b (.ok ()) :=
    set_message ordinary (Heap.get_set ..) m
  cases k
  case aggregate => exact (simple.1 rfl).elim
  case suppressed => exact (simple.2 rfl).elim
  all_goals exact .inl ⟨_,_,set,step⟩

end Mutation
end Ecma262.Runtime.ErrorAudit
