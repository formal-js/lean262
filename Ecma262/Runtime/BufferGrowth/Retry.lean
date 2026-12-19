module

public import Ecma262.Runtime.BufferGrowth.Host

@[expose] public section

namespace Ecma262.Runtime.BufferGrowth
open ReferenceRecords
open WeakConstructors (enter)
open BufferPublic (Link publicCall receiver)
open BufferConstructors (Record)
open Sharing Sharing.Grow
open Memory (Bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {r initial : Realm} {h startHeap mid base final : Heap} {δ : Dispatch} {args : List Value}
  {o fn err : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {recv v arg : Value} {access : SharedAccess}
  {c : Cell} {i len n cap size k : Nat} {b : BufferSlots} {msg : Payload} {req : Request}
local notation "dispatch" => ecmaDispatch initial opts host policy

open BufferConstructors.Growth (Terminal)
open DataBlocks (emit emit_add)
variable {reads : List Nat} {last : Nat}

/-- The head value is the pending comparison. Each subsequent item
records a failed CAS with its own bounds and reservation checks.
The final observation need not be smaller than the request. -/
inductive Reads (δ : Dispatch) (q : Request) :
    Heap → Nat → List Nat → Nat → Prop where
  | last {h : Heap} {k : Nat} (fits : k < 2^64) : Reads δ q h k [] k
  | retry {h : Heap} {k j last : Nat} {reads : List Nat} (fits : k < 2^64) (low : k < q.n) (high : q.n ≤ q.cap)
      (space : δ.host.canAllocate h (q.n-k) true = true)
      (changed : j ≠ k) (more : Reads δ q (q.read h j) j reads last) :
      Reads δ q h k (j :: reads) last

theorem Reads.first (steps : Reads δ req h k reads last) : k < 2^64 := by
  cases steps <;> assumption

theorem Reads.endpoints (steps : Reads δ req h k reads last) :
    (k :: reads).getLast? = some last ∧ last < 2^64 := by
  induction steps with
  | last bound => exact ⟨rfl,bound⟩
  | retry _ _ _ _ _ _ ih => exact ⟨by simpa using ih.1,ih.2⟩

theorem terminal_iff :
    Terminal δ req h k final out ↔
      (∃ v, Attempt δ req h k final (.ok (.inr v)) ∧ out = .ok v) ∨
      (∃ e, Attempt δ req h k final (.error e) ∧ out = .error e) := by
  constructor
  · rintro (⟨rfl,eq,rfl⟩|⟨rfl,rfl,ne,bad⟩|⟨rfl,rfl,lo,hi,space⟩)
    · exact .inl ⟨_,.same eq,rfl⟩
    · refine .inr ⟨_,?_,rfl⟩
      by_cases bounds : req.n < k ∨ req.cap < req.n
      · exact .invalid ne bounds
      · exact .failed (by omega) (by omega) (by rcases bad with low|high|no <;> first | exact no | omega)
    · exact .inl ⟨_,.installed lo hi space,rfl⟩
  · rintro (⟨_,stop,rfl⟩|⟨_,bad,rfl⟩)
    · cases stop with
      | same eq => exact .inl ⟨rfl,eq,rfl⟩
      | installed l u s => exact .inr (.inr ⟨rfl,rfl,l,u,s⟩)
    · cases bad with
      | invalid ne reason => exact .inr (.inl ⟨rfl,rfl,ne,reason.imp_right Or.inl⟩)
      | failed l _ s => exact .inr (.inl ⟨rfl,rfl,Nat.ne_of_gt l,.inr (.inr s)⟩)

/-- Arbitrarily many retries, with no spurious failed comparison and
no stale reservation reused on a later attempt. -/
theorem trace_iff (fits : k < 2^64) :
    Trace δ req h k final out ↔
    ∃ reads last, Reads δ req h k reads last ∧
      Terminal δ req (reads.foldl req.read h) last final out := by
  constructor
  · intro trace
    induction trace with
    | stop step => exact ⟨[],_,.last fits,terminal_iff.mpr (.inl ⟨_,step,rfl⟩)⟩
    | abrupt step => exact ⟨[],_,.last fits,terminal_iff.mpr (.inr ⟨_,step,rfl⟩)⟩
    | @more result before after endHeap curr next step small _ ih =>
      obtain ⟨diff,rfl,lo,hi,space⟩ := changed small step
      obtain ⟨reads,last,go,ending⟩ := ih small
      exact ⟨next :: reads,last,.retry fits lo hi space diff.symm go,ending⟩
  · rintro ⟨reads,last,prefixSteps,ending⟩
    induction prefixSteps with
    | last =>
      rcases terminal_iff.mp ending with ⟨_,stop,rfl⟩|⟨_,stop,rfl⟩
      · exact .stop stop
      · exact .abrupt stop
    | retry _ lo hi space diff more ih =>
      exact .more (.retry lo hi space more.first diff) more.first (ih more.first ending)

def events (q : Request) (reads : List Nat) :=
  reads.map fun k => lengthRead q.block .sc (q.raw k)

theorem replay (q : Request) (reads : List Nat) (h : Heap) :
    reads.foldl q.read h = emit h (events q reads) := by
  induction reads generalizing h with
  | nil => exact (DataBlocks.emit_nil _).symm
  | cons k reads ih =>
    rw [List.foldl_cons,ih,Request.read,emit_add]
    rfl

def retry (δ : Dispatch) (q : Request) : Effect Value := fun h final out =>
  ∃ first reads last, Reads δ q (q.read h first) first reads last ∧
    Terminal δ q (emit h (events q (first :: reads))) last final out

theorem retry_iff : Start δ req h final out ↔ retry δ req h final out := by
  constructor
  · rintro ⟨first,fits,trace⟩
    obtain ⟨reads,last,go,ending⟩ := (trace_iff fits).mp trace
    exact ⟨first,reads,last,go,by rw [← replay]; exact ending⟩
  · rintro ⟨first,reads,last,go,ending⟩
    rw [← replay] at ending
    exact ⟨first,go.first,(trace_iff go.first).mpr ⟨reads,last,go,ending⟩⟩

theorem retry_err {e : Abrupt} :
    retry δ req h final (.error e) ↔
    ∃ first reads last, Reads δ req (req.read h first) first reads last ∧
      final = emit h (events req (first :: reads)) ∧ e = .fault .rangeError ∧ req.n ≠ last ∧
      (req.n < last ∨ req.cap < req.n ∨ δ.host.canAllocate final (req.n-last) true = false) := by
  simp only [retry,Terminal,reduceCtorEq,and_false,false_and,false_or,or_false,Except.error.injEq]
  constructor <;> rintro ⟨first,reads,last,steps,rfl,tail⟩ <;> exact ⟨first,reads,last,steps,rfl,tail⟩

theorem retry_ok :
    retry δ req h final (.ok v) ↔
    v = .undefined ∧ ∃ first reads last, Reads δ req (req.read h first) first reads last ∧
    let observed := emit h (events req (first :: reads))
    (final = observed ∧ req.n = last) ∨ (final = req.swap observed last ∧
      last < req.n ∧ req.n ≤ req.cap ∧ δ.host.canAllocate observed (req.n-last) true = true) := by
  simp only [retry,Terminal,reduceCtorEq,and_false,false_and,false_or,Except.ok.injEq]
  constructor
  · rintro ⟨first,reads,last,steps,⟨rfl,same,rfl⟩|⟨rfl,rfl,lo,hi,space⟩⟩
    · exact ⟨rfl,first,reads,last,steps,.inl ⟨rfl,same⟩⟩
    · exact ⟨rfl,first,reads,last,steps,.inr ⟨rfl,lo,hi,space⟩⟩
  · rintro ⟨rfl,first,reads,last,steps,⟨rfl,same⟩|⟨rfl,lo,hi,space⟩⟩
    · exact ⟨first,reads,last,steps,.inl ⟨rfl,same,rfl⟩⟩
    · exact ⟨first,reads,last,steps,.inr ⟨rfl,rfl,lo,hi,space⟩⟩

end Ecma262.Runtime.BufferGrowth
