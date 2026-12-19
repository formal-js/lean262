module

public import Ecma262.Runtime.ObjectGrouping.History

@[expose] public section

namespace Ecma262.Runtime.ObjectGrouping.Entries
open ReferenceRecords
open WeakConstructors (enter)
open DestructuringAudit.Fresh (data)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r initial : Realm} {h final : Heap} {items value : Value}
    {target fn : ObjectId} {it : IteratorRecord} {s : Session}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The exact successful implicit call, after unpacking the active
builtin. A key is admitted only when conversion and the definition ran
in sequence and produced the recorded after-call heap. -/
def Applied (δ : Dispatch) (r : Realm) (target fn : ObjectId) (p : Packet)
    (k : Key) (a b : Heap) : Prop :=
  convert δ r p.raw (enter p.fetched r fn) a (.ok k) ∧
  ArrayFrom.define δ target k p.value a b (.ok ()) ∧
  p.afterCall = {b with contexts := p.fetched.contexts}

inductive Converted (δ : Dispatch) (r : Realm) (target fn : ObjectId) :
    List Packet → Rows → Prop where
  | nil : Converted δ r target fn [] []
  | cons (step : Applied δ r target fn p k a b)
      (tail : Converted δ r target fn ps rows) :
      Converted δ r target fn (p::ps) ((k,p.value)::rows)

/-- Frame solely on the two private allocations. Only the effects of
GetIterator, IteratorStepValue, the two reads and ToPropertyKey are
subject to this condition. No constraint is put on any other object,
or on the values these operations produce. -/
def Kept (target fn : ObjectId) (before after : Heap) : Prop :=
  after.objects target = before.objects target ∧ after.objects fn = before.objects fn

def Intact (δ : Dispatch) (r : Realm) (target fn : ObjectId) (p : Packet) : Prop :=
  Kept target fn p.before p.fetched ∧
    ∀ k a b, Applied δ r target fn p k a b → Kept target fn p.fetched a

structure Private (δ : Dispatch) (r : Realm) (h final : Heap) (s : Session) : Prop where
  iterator : Kept s.target s.fn (start r h s.target s.fn) s.begin
  packets : ∀ p ∈ s.packets, Intact δ r s.target s.fn p
  endStep : Kept s.target s.fn s.last final

def writeRows (c : Cell) (rows : Rows) := rows.foldl (fun c x => put c x.1 x.2) c

def lastValue (rows : Rows) (k : Key) :=
  (rows.reverse.find? (fun x => x.1 == k)).map Prod.snd

theorem ordered (c : Cell) (rows : Rows) :
    (writeRows c rows).base.order =
      rows.foldl (fun ks row => includeKey ks row.1) c.base.order := by
  induction rows generalizing c with
  | nil => rfl
  | cons row rows ih => exact ih (put c row.1 row.2)

theorem last (c : Cell) (rows : Rows) (k : Key) :
    (writeRows c rows).base.own k =
      ((lastValue rows k).map data).or (c.base.own k) := by
  induction rows generalizing c with
  | nil => rfl
  | cons row rows ih =>
    change (writeRows (put c row.1 row.2) rows).base.own k = _
    rw [ih]
    simp only [lastValue,List.reverse_cons,List.find?_append]
    cases rows.reverse.find? (fun x => x.1 == k) with
    | none =>
      by_cases eq : k = row.1
      · subst k; simp [put,Ordinary.put]
      · simp [put,Ordinary.put,eq,Ne.symm eq]
    | some _ => rfl

variable {p : Packet} {ps : List Packet} {c : Cell}

theorem Processed.result (step : Processed dispatch r it target fn p)
    (frame : Intact dispatch r target fn p) (ne : fn ≠ target)
    (entry : Adder r p.before fn target) (live : p.before.objects target = some c)
    (plain : Plain (some r.objectProto) c) :
    ∃ k a b, Applied dispatch r target fn p k a b ∧
      p.afterCall.objects target = some (put c k p.value) ∧
      Plain (some r.objectProto) (put c k p.value) ∧
      Adder r p.afterCall fn target := by
  obtain ⟨v,ran⟩ := step.called
  have fnFound : Adder r p.fetched fn target := entry.after frame.1.2
  obtain ⟨b,add,back⟩ := (invoke_adder fnFound).mp ran
  obtain ⟨a,k,name,tail⟩ := followed_ok.mp add
  obtain ⟨_,_,define,rfl,eq⟩ := followed_ok.mp tail
  have act : Applied dispatch r target fn p k a _ := ⟨name,define,back⟩
  have keep := frame.2 _ _ _ act
  have atObj := keep.1.trans (frame.1.1.trans live)
  rw [← ArrayFrom.run_define] at define
  obtain ⟨same,_⟩ := (plain.define atObj k p.value _ _).mp define
  refine ⟨_,_,_,act,?_,plain.put_data _ _,fnFound.after ?_⟩
  · rw [back,same]; exact Heap.get_set ..
  · rw [back,same]; exact (Heap.get_other _ _ _ _ ne).trans keep.2

theorem History.result (trace : History dispatch r it target fn h final ps)
    (frame : ∀ p ∈ ps, Intact dispatch r target fn p) (ne : fn ≠ target)
    (entry : Adder r h fn target) (live : h.objects target = some c)
    (plain : Plain (some r.objectProto) c) :
    ∃ rows, Converted dispatch r target fn ps rows ∧
      final.objects target = some (writeRows c rows) ∧
      Plain (some r.objectProto) (writeRows c rows) ∧ Adder r final fn target := by
  induction trace generalizing c with
  | empty => exact ⟨[],.nil,live,plain,entry⟩
  | more step _ ih =>
    obtain ⟨k,_,_,act,new,shape,ok⟩ := step.result (frame _ (by simp)) ne entry live plain
    obtain ⟨rows,converted,found,valid,fn⟩ :=
      ih (fun p mem => frame p (List.mem_cons_of_mem _ mem)) ok new shape
    exact ⟨_::rows,.cons act converted,found,valid,fn⟩

/-- The complete property domain, prototype, attributes and value of
every field. The first occurrence fixes insertion order, the last fixes
the value. No conversion of an entry value is performed. -/
structure Result (r : Realm) (target : ObjectId) (final : Heap) (rows : Rows) (c : Cell) : Prop where
  live : final.objects target = some c
  plain : Plain (some r.objectProto) c
  order : c.base.order = ObjectGrouping.order rows
  fields : ∀ k, c.base.own k = (lastValue rows k).map data

theorem Recorded.result (trace : Recorded dispatch r items h final s)
    (frame : Private dispatch r h final s) :
    ∃ rows c, Converted dispatch r s.target s.fn s.packets rows ∧
      Result r s.target final rows c ∧ Adder r final s.fn s.target := by
  have live : s.begin.objects s.target = some (targetCell r) :=
    frame.iterator.1.trans ((other trace.separate.symm).trans (Heap.get_set ..))
  have fn : Adder r s.begin s.fn s.target := (adder ..).after frame.iterator.2
  obtain ⟨rows,converted,fields,plain,fn'⟩ :=
    trace.history.result frame.packets trace.separate fn live (Plain.empty _)
  refine ⟨rows,_,converted,⟨frame.endStep.1.trans fields,plain,ordered _ _,?_⟩,
    fn'.after frame.endStep.2⟩
  intro k
  rw [last]
  cases lastValue rows k <;> rfl

theorem public_result (ins : ObjectPublic.Installed r h)
    (act : Runs dispatch h (ObjectPublic.publicCall r (.ctor .fromEntries) recv args)
      final (.ok value)) :
    ∃ method body s, ObjectPublic.Link r h (.ctor .fromEntries) method ∧
      Recorded dispatch r (argument args 0) (enter h r method) body s ∧
      value = .object s.target ∧ final = {body with contexts := h.contexts} ∧
      (Private dispatch r (enter h r method) body s →
        ∃ rows c, Converted dispatch r s.target s.fn s.packets rows ∧
          Result r s.target final rows c ∧ Adder r final s.fn s.target) := by
  obtain ⟨method,link⟩ := ins.methods (.ctor .fromEntries) rfl
  have eq := ObjectPublic.observed (f := final) (out := .ok value) (initial := initial) (opts := opts) (host := host)
    (policy := policy) (recv := recv) (args := args) (sem := run dispatch (fromEntries r
      (argument args 0))) ins link rfl
  obtain ⟨body,run,rfl⟩ := eq.mp act
  obtain ⟨s,trace,res⟩ := recorded.mp run
  refine ⟨method,body,s,link,trace,res,rfl,?_⟩
  intro frame
  obtain ⟨_,_,converted,p,entry⟩ := trace.result frame
  exact ⟨_,_,converted,⟨p.live,p.plain,p.order,p.fields⟩,entry.after rfl⟩

end Ecma262.Runtime.ObjectGrouping.Entries
