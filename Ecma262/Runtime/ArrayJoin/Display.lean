module

public import Ecma262.Runtime.ArrayJoin.Boundary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}


open RegExpReplaceAudit (readKey)
open WeakConstructors (Entry wrap enter)
open Flatten (Installed publicCall)
open StandardConstructors.Generic (sized size)
variable {base : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {fn : ObjectId} {c : Cell}
local notation "dispatch" => ecmaDispatch base opts host policy

/-- The live callability slot of the value just read determines the
branch. Primitive values always select the intrinsic. -/
def selected (r : Realm) (h : Heap) (v : Value) (target : ObjectId) : Prop :=
  match v with
  | .object f => ∃ c, h.objects f = some c ∧
      target = if c.callable then f else r.objectToString
  | _ => target = r.objectToString

theorem choose :
    (followed (slot Cell.callable v) fun yes =>
      dispatchCall δ (if yes then v else .object r.objectToString) (.object o) []) h final out ↔
      ∃ target, selected r h v target ∧ Runs δ h (call (.object target) (.object o) []) final out := by
  cases v <;> try solve | simp only [slot,followed_success,selected,Bool.false_eq_true,ite_false,
    exists_eq_left,← run_call,run]
  simp only [slot,CallAudit.followed_assoc,followed_success,selected]
  constructor
  · rintro (⟨_,c,⟨_,see,rfl,eq⟩,invoke⟩ | ⟨_,⟨_,_,_,eq⟩,_⟩) <;> cases eq
    refine ⟨_,⟨c,see,rfl⟩,?_⟩
    rw [← run_call] at invoke
    cases live : c.callable <;> rw [live] at invoke <;> exact invoke
  · rintro ⟨_,⟨c,see,rfl⟩,invoke⟩
    refine .inl ⟨h,c,⟨_,see,rfl,rfl⟩,?_⟩
    simp only [← run_call]
    cases live : c.callable <;> rw [live] at invoke <;> exact invoke

/-- This characterization accepts arbitrary callback results. ToString
is never applied to the return value. Getter and callback throws retain
their own final heaps. -/
theorem display_exact :
    Runs δ h (arrayToString r recv) final out ↔
      (∃ e, objectFor r recv h final (.error e) ∧ out = .error e) ∨
      ∃ m o, objectFor r recv h m (.ok o) ∧
        ((∃ e, readKey δ o (key "join") m final (.error e) ∧ out = .error e) ∨
        ∃ z v, readKey δ o (key "join") m z (.ok v) ∧
          ∃ f, selected r z v f ∧ Runs δ z (call (.object f) (.object o) []) final out) := by
  change run δ _ _ _ _ ↔ _
  rw [run_display,display]
  rw [followed,or_comm]
  apply or_congr_right
  refine exists_congr fun m => exists_congr fun o => and_congr_right fun _ => ?_
  rw [followed,or_comm]
  apply or_congr_right
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => choose

/-- Generic receiver with a custom join chosen from installed methods. -/
def custom (fn : ObjectId) : Cell :=
  {base := (sized 0 true).base.put (key "join") ⟨.data (.object fn) true,true,true⟩}

theorem custom_join (found : h.objects o = some (custom fn))
    (live : h.objects fn = some c) (ready : c.callable = true) :
    display dispatch r (.object o) h final out ↔ Runs dispatch h (call (.object fn) (.object o) []) final out := by
  have getJoin : TemplateAudit.Exact dispatch h (get o (key "join")) h (.object fn) := by
    apply ProxyAudit.exact_data (w := true) (e := true) (b := true) found ⟨rfl,fun _ => rfl⟩
    simp [custom,Ordinary.put]
  rw [← run_display,run,display_exact]
  simp only [readKey,← run_invoke,run,objectFor,success,selected]
  constructor
  · rintro (⟨_,⟨_,eq⟩,_⟩ | ⟨_,_,⟨rfl,eq⟩,tail⟩) <;> cases eq
    rcases tail with ⟨_,bad,_⟩ | ⟨_,_,read,f,choice,done⟩
    · cases ((getJoin _ _).mp bad).2
    obtain ⟨rfl,eq⟩ := (getJoin _ _).mp read
    cases eq
    simp [live,ready] at choice
    rw [choice] at done
    exact done
  · exact fun done => .inr ⟨_,_,⟨rfl,rfl⟩,.inr ⟨_,_,getJoin.run,fn,⟨c,live,by simp [ready]⟩,done⟩⟩


private theorem custom_zero (found : h.objects o = some (custom fn)) :
    Runs dispatch h (ArrayFn.receiver r (.object o)) h (.ok (o,0)) := by
  apply StandardConstructors.Generic.asReceiver (w := true) found rfl rfl _ (by decide)
  simp [custom,Ordinary.put,show lengthKey ≠ key "join" by decide,(size 0 true).2.2.1]

theorem uses_includes (found : h.objects o = some (custom fn))
    (entry : Entry r h fn (.array .includes) (lit "includes") 1 false) :
    display dispatch r (.object o) h h (.ok (.boolean false)) := by
  obtain ⟨_,see,_,_,callable,_⟩ := entry.live
  rw [custom_join found see callable,entry.call_iff,wrap,GlobalAudit.restored]
  refine ⟨enter h r fn,BufferConstructors.exposed_ok.mpr ?_,rfl⟩
  change Runs _ _ (ArrayFn.includes r (.object o) .undefined .undefined) _ _
  rw [ArrayFn.includes]
  exact Runs.bind_normal (custom_zero found) .done

/-- Array.prototype.toString may itself return a Boolean. Allocate a
generic receiver with its own join equal to Array.prototype.includes.
The callback receives that object and reads its zero length. -/
theorem non_string (ins : Installed r h) (fresh : h.objects o = none) (args : List Value) :
    ∃ fn, Flatten.Link r h (lit "includes") 1 (.array .includes) fn ∧
      Runs dispatch (h.set o (custom fn))
        (publicCall r (lit "toString") (.object o) args) (h.set o (custom fn))
          (.ok (.boolean false)) := by
  obtain ⟨f,link⟩ := ArrayPublic.entry (op := .includes) (name := lit "includes")
    (arity := 1) ins (by decide)
  let new := h.set o (custom f)
  obtain ⟨outer,_,actual⟩ := public_display (base := base) (opts := opts) (host := host)
    (policy := policy) (extend_heap ins fresh (custom f)) (.object o) args
  have created : new.objects o = some (custom f) := by simp [new,Heap.set]
  obtain ⟨c,see,rest⟩ := link.2.live
  have diff : f ≠ o := by rintro rfl; rw [fresh] at see; contradiction
  have kept : new.objects f = some c := by simp [new,Heap.set,diff,see]
  refine ⟨f,link,(actual _ _).mpr ⟨enter new r outer,?_,rfl⟩⟩
  exact uses_includes created ⟨c,kept,rest⟩

end Ecma262.Runtime.ArrayJoin
