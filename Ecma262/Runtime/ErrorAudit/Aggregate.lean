module

public import Ecma262.Runtime.ErrorAudit.Elements
public import Ecma262.Runtime.ObjectLists.Products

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

namespace Aggregate
open ArgumentAudit (Collect sync stepValue)
open ErrorFamilies (put)
open DestructuringAudit.Fresh (Ready lengthAfter data)
open ObjectLists (array)

variable {it : IteratorRecord} {xs vs : List Value} {a : ObjectId}

/-- A finite prefix consists solely of successful non-final IteratorStepValue
operations. No close, next call or return lookup is hidden in the endpoint. -/
inductive Yields (δ : Dispatch) (r : Realm) (it : IteratorRecord) :
    Heap → List Value → Heap → Prop
  | nil {h : Heap} : Yields δ r it h [] h
  | cons {h mid final : Heap} {v : Value} {vs : List Value} (step : stepValue δ r it h mid (.ok (some v))) (more : Yields δ r it mid vs final) :
      Yields δ r it h (v::vs) final

theorem collected :
    Collect δ r it xs h final out ↔
      ∃ vs mid, Yields δ r it h vs mid ∧
        ((stepValue δ r it mid final (.ok none) ∧ out = .ok (xs ++ vs)) ∨
          ∃ e, stepValue δ r it mid final (.error e) ∧ out = .error e) := by
  constructor
  · intro ran
    induction ran with
    | done last => exact ⟨_,_,.nil,.inl ⟨last,by rw [List.append_nil]⟩⟩
    | error bad => exact ⟨_,_,.nil,.inr ⟨_,bad,rfl⟩⟩
    | yield first _ ih =>
      obtain ⟨_,_,more,last⟩ := ih
      refine ⟨_,_,.cons first more,?_⟩
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using last
  · rintro ⟨vs,_,prefixRun,last⟩
    induction prefixRun generalizing xs with
    | nil =>
      rcases last with ⟨done,rfl⟩|⟨_,bad,rfl⟩
      · rw [List.append_nil]; exact .done done
      · exact .error bad
    | cons first _ ih =>
      apply Collect.yield first
      apply ih
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using last

theorem exhausted :
    Collect δ r it [] h final (.ok vs) ↔
      ∃ mid, Yields δ r it h vs mid ∧ stepValue δ r it mid final (.ok none) := by
  rw [collected]
  simp
  constructor
  · rintro ⟨_,_,p,done,rfl⟩; exact ⟨_,p,done⟩
  · rintro ⟨_,p,done⟩; exact ⟨_,_,p,done,rfl⟩

theorem stopped :
    Collect δ r it [] h final (.error e) ↔
      ∃ vs mid, Yields δ r it h vs mid ∧ stepValue δ r it mid final (.error e) := by
  rw [collected]
  simp

def toArray (δ : Dispatch) (r : Realm) (source : Value) (h : Heap)
    (vs : List Value) (after : Heap) : Prop :=
  ∃ start it mid, sync δ r source h start (.ok it) ∧ Yields δ r it start vs mid ∧
    stepValue δ r it mid after (.ok none)

/-- Full step order, including the distinction between omitted and
present but undefined cause and the possibility of reentrant mutation.
Array allocation is after exhaustion, not between iterator calls. -/
def wrote (δ : Dispatch) (r : Realm) (args : List Value) (o : ObjectId) (h z : Heap) : Prop :=
  ∃ first second vs after placed a,
    message δ r o (argument args 1) h first (.ok ()) ∧
    cause δ o (argument args 2) first second (.ok ()) ∧
    toArray δ r (argument args 0) second vs after ∧ array r vs after placed (.ok a) ∧
    put δ o (key "errors") (.object a) placed z (.ok ())

theorem success_iff (ins : Installed r h) :
    Runs dispatch h (construct (r.errorConstructor .aggregate) args) final (.ok o) ↔
      h.objects o = none ∧ ∃ last, wrote dispatch r args o (newborn h r .aggregate o) last ∧
        final = {last with contexts := h.contexts} := by
  rw [direct_ok (ins.family .aggregate)]
  apply and_congr_right; intro _
  apply exists_congr; intro last
  apply and_congr_left; intro _
  simp only [initialization,ErrorFamilies.fields,ErrorFamilies.messageIndex,errors,
    followed_ok,exhausted,ObjectLists.run_array (TemplateAudit.ecma _ _ _ _)]
  constructor
  · rintro ⟨_,_,msg,_,_,install,_,_,iter,_,_,⟨_,more,done⟩,_,_,made,added⟩
    exact ⟨_,_,_,_,_,_,msg,install,⟨_,_,_,iter,more,done⟩,made,added⟩
  · rintro ⟨_,_,_,_,_,_,msg,install,⟨_,_,_,iter,more,done⟩,made,added⟩
    exact ⟨_,_,msg,_,_,install,_,_,iter,_,_,⟨_,more,done⟩,_,_,made,added⟩

/-- The last alternative models a failed definition on an arbitrary
heap. The field theorem excludes it while the fresh object is intact.
CreateArrayFromList has no abrupt result. -/
def failed (δ : Dispatch) (r : Realm) (args : List Value) (o : ObjectId) (h z : Heap)
    (err : Abrupt) : Prop :=
  message δ r o (argument args 1) h z (.error err) ∨
  ∃ first, message δ r o (argument args 1) h first (.ok ()) ∧
    (cause δ o (argument args 2) first z (.error err) ∨
    ∃ second, cause δ o (argument args 2) first second (.ok ()) ∧
      (sync δ r (argument args 0) second z (.error err) ∨
      ∃ start it, sync δ r (argument args 0) second start (.ok it) ∧
        ∃ vs mid, Yields δ r it start vs mid ∧
          (stepValue δ r it mid z (.error err) ∨
          ∃ after placed a, stepValue δ r it mid after (.ok none) ∧
            array r vs after placed (.ok a) ∧ put δ o (key "errors") (.object a) placed z (.error err))))

theorem failure_iff (ins : Installed r h) :
    Runs dispatch h (construct (r.errorConstructor .aggregate) args) final (.error e) ↔
      ∃ o f last raw, h.objects o = none ∧ failed dispatch r args o
        (newborn h r .aggregate o) f raw ∧ Published r f raw last e ∧
        final = {last with contexts := h.contexts} := by
  rw [direct_error (ins.family .aggregate)]
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => ?_
  simp only [initialization,ErrorFamilies.fields,ErrorFamilies.messageIndex,errors,failed,
    followed_error,stopped,exhausted,ObjectLists.run_array (TemplateAudit.ecma _ _ _ _)]
  have unitExists (P : Unit → Prop) : (∃ u, P u) ↔ P () := ⟨fun ⟨(),p⟩ => p,fun p => ⟨(),p⟩⟩
  simp only [unitExists]
  refine or_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ =>
    or_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ =>
    or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => ?_)))
  constructor
  · rintro (⟨_,_,steps,bad⟩|⟨_,_,⟨_,steps,done⟩,bad|⟨_,_,made,err⟩⟩)
    · exact ⟨_,_,steps,.inl bad⟩
    · obtain ⟨_,_,eq,_⟩ := bad; cases eq
    · exact ⟨_,_,steps,.inr ⟨_,_,_,done,made,err⟩⟩
  · rintro ⟨_,_,steps,bad|⟨_,_,_,done,made,err⟩⟩
    · exact .inl ⟨_,_,steps,bad⟩
    · exact .inr ⟨_,_,⟨_,steps,done⟩,.inr ⟨_,_,made,err⟩⟩

theorem installed (made : array r vs h mid (.ok a))
    (still : h.objects o = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (ext : c.base.extensible = true)
    (empty : c.base.own (key "errors") = none) :
    let result := RealmStages.data c (key "errors") (.object a)
    let z := mid.set o result
    o ≠ a ∧
    (∀ f out, put dispatch o (key "errors") (.object a) mid f out ↔
      f = z ∧ out = .ok ()) ∧
    z.objects o = some result ∧ result.hasErrorData = c.hasErrorData ∧
    result.base.own (key "errors") = some (StandardObjects.Attributes.data {} (.object a)) ∧
    (∀ k, k ≠ key "errors" → result.base.own k = c.base.own k) ∧
    ∃ d, z.objects a = some d ∧ Ready d (lengthAfter vs.length) ∧
      d.base.prototype = some r.arrayProto ∧
      ∀ idx j v, Ordinary.arrayIndex idx = some j → vs[j]? = some v →
        d.base.own idx = some (data v) := by
  intro result z
  obtain ⟨fresh,d,seen,ready,proto,contents⟩ := entries made
  have diff : o ≠ a := by intro eq; rw [eq,fresh] at still; contradiction
  have found := (preserve made diff).trans still
  refine ⟨diff,fun _ _ => field (RegExpInstances.ecma _ _ _ _) found kind plain ext empty,
    Heap.get_set ..,rfl,rfl,?_,d,(Heap.get_other _ _ _ _ (Ne.symm diff)).trans seen,ready,proto,contents⟩
  intro k ne
  simp [result,RealmStages.data,Ordinary.put,ne]

/-- Existence of the full successful constructor run after arbitrary
message, options and iteration effects. The assumptions on the receiver
are checked at the final definition site. No bound on vs is needed. -/
theorem finish (ins : Installed r h) (fresh : h.objects o = none)
    {first second after : Heap}
    (msg : message dispatch r o (argument args 1) (newborn h r .aggregate o) first (.ok ()))
    (options : cause dispatch o (argument args 2) first second (.ok ()))
    (iter : toArray dispatch r (argument args 0) second vs after)
    (still : after.objects o = some c) (kind : c.flavor = .ordinary)
    (plain : c.typedArray = none) (ext : c.base.extensible = true)
    (empty : c.base.own (key "errors") = none) (free : after.objects a = none) :
    o ≠ a ∧ ∃ z d, Runs dispatch h (construct (r.errorConstructor .aggregate) args) z (.ok o) ∧
      z.contexts = h.contexts ∧
      z.objects o = some (RealmStages.data c (key "errors") (.object a)) ∧
      z.objects a = some d ∧ Ready d (lengthAfter vs.length) ∧
      d.base.prototype = some r.arrayProto ∧
      ∀ idx j v, Ordinary.arrayIndex idx = some j → vs[j]? = some v →
        d.base.own idx = some (data v) := by
  obtain ⟨placed,made⟩ := ObjectLists.possible r vs free
  obtain ⟨diff,set,obj,_,_,_,d,contents⟩ := installed (initial := initial) (opts := opts)
    (host := host) (policy := policy) made still kind plain ext empty
  let z := placed.set o (RealmStages.data c (key "errors") (.object a))
  refine ⟨diff,{z with contexts := h.contexts},d,?_,rfl,obj,contents⟩
  exact (success_iff ins).mpr ⟨fresh,z,⟨_,_,_,_,_,_,msg,options,iter,made,
    (set z (.ok ())).mpr ⟨rfl,rfl⟩⟩,rfl⟩

end Aggregate
end Ecma262.Runtime.ErrorAudit
