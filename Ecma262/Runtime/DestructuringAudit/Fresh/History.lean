module

public import Ecma262.Runtime.DestructuringAudit.Fresh.Definition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DestructuringAudit.Fresh
open ArgumentAudit
set_option maxRecDepth 8192
set_option exponentiation.threshold 2200
open TemplateAudit (Arrays)

abbrev Position := IteratorRecord × Nat

/-- Only heaps reached by earlier successful iterations of this same
rest collection are considered. No assumption on the order, yield count
or effects on any other part of the heap is required. -/
inductive Prefix (δ : Dispatch) (r : Realm) (o : ObjectId) (start : Heap) (initial : Position) :
    Position → Heap → Prop where
  | startAt : Prefix δ r o start initial initial start
  | advance (prior : Prefix δ r o start initial (it,i) h) (openIt : it.done = false)
      (item : stepValue δ r it h mid (.ok (some value)))
      (write : appendValue δ o i value mid stored (.ok ())) :
      Prefix δ r o start initial (it,i+1) stored

def Unchanged (δ : Dispatch) (r : Realm) (o : ObjectId) (start : Heap) (initial : Position) : Prop :=
  ∀ {it i h mid out}, Prefix δ r o start initial (it,i) h → it.done = false →
    stepValue δ r it h mid out → mid.objects o = h.objects o

inductive Rendered (n : Number) (s : JSString) : Prop where
  | choice (text : Number.ToString n decimal s)

abbrev Log := List (JSString × Value)

/-- The loop without the raw failed-definition branch. The actual render
choice and value are recorded at each successful step. The only possible
abrupt result comes from IteratorStepValue. -/
inductive History (δ : Dispatch) (r : Realm) (o : ObjectId) :
    Position → Heap → Heap → Outcome Result → Log → Prop where
  | finished (done : it.done = true) :
      History δ r o (it,i) h h (.ok (it,.ok ())) []
  | endOfInput (openIt : it.done = false) (last : stepValue δ r it h final (.ok none)) :
      History δ r o (it,i) h final (.ok (it.finish,.ok ())) []
  | failed (openIt : it.done = false) (bad : stepValue δ r it h final (.error err)) :
      History δ r o (it,i) h final (.ok (it.finish,.error err)) []
  | more (openIt : it.done = false) (item : stepValue δ r it h mid (.ok (some v)))
      (live : mid.objects o = some c) (ready : Ready c (lengthAfter i))
      (format : Rendered (Number.ofInt i) s)
      (tail : History δ r o (it,i+1)
        (mid.set o (install c (lengthAfter i) i (.str s) v)) final out log) :
      History δ r o (it,i) h final out ((s,v) :: log)

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {atPos startPos : Position}
    {h start final : Heap} {out : Outcome Result} {c : Cell} {writes : Log}

theorem History.original (arrays : Arrays δ)
    (proof : History δ r o atPos h final out writes) :
    Gather δ r o atPos h final out := by
  induction proof with
  | finished done => exact .finished done
  | endOfInput op last => exact .endOfInput op last
  | failed op bad => exact .failed op bad
  | more op item live ready format _ ih =>
    cases format with | choice format =>
      exact .more op item ((append_iff arrays live ready _ _).mpr ⟨_,format,rfl,rfl⟩) ih

theorem history (arrays : Arrays δ) (frame : Unchanged δ r o start startPos)
    (prior : Prefix δ r o start startPos atPos h)
    (live : h.objects o = some c) (ready : Ready c (lengthAfter atPos.2))
    (proof : Gather δ r o atPos h final out) :
    ∃ writes, History δ r o atPos h final out writes := by
  induction proof generalizing c with
  | finished done => exact ⟨_,.finished done⟩
  | endOfInput op last => exact ⟨_,.endOfInput op last⟩
  | failed op bad => exact ⟨_,.failed op bad⟩
  | failedDefinition op item write =>
    have present := (frame prior op item).trans live
    obtain ⟨_,_,_,bad⟩ := (append_iff arrays present ready _ _).mp write
    contradiction
  | @more cur ini mid value i stored last answer op item write _ ih =>
    have present := (frame prior op item).trans live
    obtain ⟨s,format,rfl,_⟩ := (append_iff arrays present ready _ _).mp write
    have next := (ready.install format value).ready
    dsimp only at next
    rw [next_length] at next
    obtain ⟨_,rest⟩ := ih (prior.advance op item write) (Heap.get_set ..) next
    exact ⟨_,.more op item present ready (.choice format) rest⟩


theorem history_iff (arrays : Arrays δ) (frame : Unchanged δ r o h atPos)
    (live : h.objects o = some c) (ready : Ready c (lengthAfter atPos.2)) :
    Gather δ r o atPos h final out ↔ ∃ writes, History δ r o atPos h final out writes :=
  ⟨history arrays frame .startAt live ready,fun ⟨_,proof⟩ => proof.original arrays⟩

theorem History.reply (proof : History δ r o atPos h final out writes) :
    ∃ result, out = .ok (atPos.1.finish,result) := by
  induction proof with
  | finished done =>
    refine ⟨.ok (),?_⟩
    simp only [IteratorRecord.finish]
    congr
    rw [← done]
  | endOfInput | failed => exact ⟨_,rfl⟩
  | more _ _ _ _ _ _ ih => exact ih

/-- Search from the last yielded pair, so a repeated non-index key
observes the most recent write. -/
def lastValue (writes : Log) (k : Key) : Option Value :=
  (writes.reverse.find? (fun pair => Key.str pair.1 == k)).map Prod.snd

private theorem last_cons (s : JSString) (v : Value) (rest : Log) (k : Key) :
    lastValue ((s,v) :: rest) k =
      (lastValue rest k).or (if k = .str s then some v else none) := by
  simp only [lastValue,List.reverse_cons,List.find?_append]
  cases rest.reverse.find? (fun pair => Key.str pair.1 == k)
  · by_cases same : k = .str s
    · subst k; simp
    · simp [same,Ne.symm same]
  · rfl

structure Contents (original now : Cell) (index : Nat) (writes : Log) : Prop where
  ready : Ready now (lengthAfter (index + writes.length))
  proto : now.base.prototype = original.base.prototype
  fields : ∀ k, k ≠ lengthKey →
    now.base.own k = ((lastValue writes k).map data).or (original.base.own k)

theorem Contents.base (ready : Ready c (lengthAfter i)) : Contents c c i [] :=
  ⟨ready,rfl,fun _ _ => rfl⟩

theorem Contents.extend {b : Cell} (ready : Ready c (lengthAfter i))
    (format : Number.ToString (Number.ofInt i) decimal s)
    (later : Contents (install c (lengthAfter i) i (.str s) v) b (i+1) writes) :
    Contents c b i ((s,v) :: writes) := by
  have post := ready.install format v
  refine ⟨?_,later.proto.trans post.proto,?_⟩
  · rw [List.length_cons,show i + (writes.length + 1) = i+1+writes.length by omega]
    exact later.ready
  intro k ne
  rw [later.fields k ne,last_cons]
  cases lastValue writes k with
  | some _ => rfl
  | none =>
    by_cases same : k = .str s
    · subst k
      rw [post.written,ite_eq_left rfl]; rfl
    · rw [post.kept k same ne,ite_eq_right same]; rfl


/-- Every yield increments the mathematical counter, but length saturates
at 2^32 − 1. Each successful write updates exactly its rendered key and
possibly length. The same conclusion holds for the prefix preceding a
failed IteratorStepValue. -/
theorem History.contents (arrays : Arrays δ) (frame : Unchanged δ r o start startPos)
    (prior : Prefix δ r o start startPos atPos h) (live : h.objects o = some c)
    (ready : Ready c (lengthAfter atPos.2))
    (proof : History δ r o atPos h final out writes) :
    ∃ b, final.objects o = some b ∧ Contents c b atPos.2 writes := by
  induction proof generalizing c with
  | finished done => exact ⟨_,live,.base ready⟩
  | endOfInput op last =>
    exact ⟨_,(frame prior op last).trans live,.base ready⟩
  | failed op bad =>
    exact ⟨_,(frame prior op bad).trans live,.base ready⟩
  | @more it ini mid v saved i s after outcome log op item present ok format rest ih =>
    have eq := Option.some.inj (present.symm.trans ((frame prior op item).trans live))
    subst saved
    cases format with
    | choice format =>
      have updated := (ok.install format v).ready
      rw [next_length] at updated
      have written := (append_iff arrays present ok i v).mpr ⟨s,format,rfl,rfl⟩
      obtain ⟨b,found,fields⟩ :=
        ih (prior.advance op item written) (Heap.get_set ..) updated
      exact ⟨b,found,.extend ok format fields⟩

theorem History.rendered {j : Nat} (proof : History δ r o atPos h final out writes)
    (indexed : writes[j]? = some (s,v)) :
    Number.ToString (Number.ofInt (↑(atPos.2 + j : Nat))) decimal s := by
  induction proof generalizing j with
  | finished | endOfInput | failed => simp at indexed
  | more op item _ _ format _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at indexed
      obtain ⟨rfl,rfl⟩ := indexed
      cases format with | choice f => exact f
    | succ j =>
      have later := ih (j := j) indexed
      simp only [Nat.add_right_comm _ 1 j,Nat.add_assoc] at later
      exact later

end Ecma262.Runtime.DestructuringAudit.Fresh
