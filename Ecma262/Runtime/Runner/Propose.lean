module

public import Ecma262.Runtime.MemoryTrace
public import Ecma262.Memory.Composition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.Runner.Propose
open Memory

/-- This is a single-agent proposal policy. The model's coherence
check still quantifies over intervening writes at an integer address,
so a proposed execution requires independent validation. -/
def WritesAt (m : MemoryEntry) (block addr : Nat) : Prop :=
  m.event.writes ∧ ∃ r, m.event.region = some r ∧ r.block = block ∧ r.contains addr

private def covers (m : MemoryEntry) (block addr : Nat) : Bool :=
  match m.event with
  | .write r .. | .rmw r .. =>
    r.block == block && decide (r.start ≤ addr) && decide (addr < r.start + r.size)
  | _ => false

private theorem covers_iff (m : MemoryEntry) (block addr : Nat) :
    covers m block addr = true ↔ WritesAt m block addr := by
  rcases m with ⟨(_|_|_|_|_),_⟩ <;>
    simp [covers,WritesAt,Event.writes,Event.region,Region.contains,and_assoc]

structure Latest (log : List MemoryEntry) (block addr i : Nat) (m : MemoryEntry) : Prop where
  found : log[i]? = some m
  writes : WritesAt m block addr
  newest : ∀ j w, log[j]? = some w → WritesAt w block addr → j ≤ i

/-- Only the index and the entry are retained. Payload computation
is deferred until a byte is requested, so extracting source indices
never re-executes an atomic modify operation. -/
private def search (block addr : Nat) : List MemoryEntry → Nat → Option (Nat × MemoryEntry)
  | [], _ => none
  | m :: rest, n =>
    if covers m block addr then some (n-1,m) else search block addr rest (n-1)

private theorem splitIndex {xs : List MemoryEntry} {m w : MemoryEntry}
    (found : (xs ++ [m])[j]? = some w) :
    xs[j]? = some w ∨ (j = xs.length ∧ w = m) := by
  rw [List.getElem?_append] at found
  split at found
  · exact .inl found
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
    simp only [List.length_singleton] at lt
    have eq : j = xs.length := by omega
    exact .inr ⟨eq,by simpa [eq,eq_comm] using found⟩

private theorem search_spec (block addr : Nat) (rev : List MemoryEntry) :
    match search block addr rev rev.length with
    | none => ∀ (j : Nat) w, rev.reverse[j]? = some w → ¬ WritesAt w block addr
    | some (i,m) => Latest rev.reverse block addr i m := by
  induction rev with
  | nil => simp [search]
  | cons m rest ih =>
    simp only [List.reverse_cons,List.length_cons,search,Nat.add_sub_cancel]
    by_cases yes : covers m block addr = true
    · rw [ite_eq_left yes]; dsimp only
      refine ⟨by simp,(covers_iff ..).mp yes,?_⟩
      intro j w found _
      obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp found
      simp at h
      omega
    · rw [ite_eq_right yes]
      rw [covers_iff] at yes
      generalize eq : search block addr rest rest.length = answer at ih ⊢
      cases answer with
      | none =>
        intro j w found
        rcases splitIndex found with earlier|⟨_,rfl⟩
        · exact ih j w earlier
        · exact yes
      | some pair =>
        obtain ⟨i,b⟩ := pair
        change Latest _ _ _ _ _ at ih
        obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp ih.found
        refine ⟨by rw [List.getElem?_append_left bound]; exact ih.found,ih.writes,?_⟩
        intro j w found writes
        rcases splitIndex found with earlier|⟨_,rfl⟩
        · exact ih.newest j w earlier writes
        · exact (yes writes).elim

private structure Cursor (log : List MemoryEntry) where
  rev : List MemoryEntry
  len : Nat
  reverse : rev.reverse = log
  length : len = rev.length

private def cursor (log : List MemoryEntry) : Cursor log :=
  ⟨log.reverse,log.length,List.reverse_reverse _,List.length_reverse.symm⟩

private structure Hit (log : List MemoryEntry) where
  index : Fin log.length
  entry : MemoryEntry
  address : Nat

private theorem selected {log : List MemoryEntry} {cur : Cursor log}
    (hit : search block addr cur.rev cur.len = some (i,m)) : Latest log block addr i m := by
  have ok := search_spec block addr cur.rev
  rw [← cur.length,hit,cur.reverse] at ok
  exact ok

private def find {log : List MemoryEntry} (cur : Cursor log) (block addr : Nat) :
    Option (Hit log) :=
  match h : search block addr cur.rev cur.len with
  | none => none
  | some (i,m) =>
    some ⟨⟨i,by obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (selected h).found; exact lt⟩,m,addr⟩

private theorem find_hit {log : List MemoryEntry} {cur : Cursor log} {hit : Hit log}
    (found : find cur block addr = some hit) :
    Latest log block addr hit.index.val hit.entry ∧ hit.address = addr := by
  unfold find at found
  split at found
  · cases found
  · rename_i i m result
    cases found
    exact ⟨selected result,rfl⟩

/-- One reversal for the whole request. Every search stops at the first
matching event in reverse chronological order. A missing source at any
position rejects the whole list without shifting later source indices. -/
private def gather (log : List MemoryEntry) (r : Region) : Option (List (Hit log)) :=
  let cur := cursor log
  (List.range r.size).mapM fun i => find cur r.block (r.start+i)

def byteAt (m : MemoryEntry) (addr : Nat) : Option (Fin 256) :=
  match m.event with
  | .write r _ _ payload => payload[addr - r.start]?
  | .rmw r payload op => (op m.chosen payload)[addr - r.start]?
  | _ => none

/-- The read uses all earlier events in the supplied log. No initial
zero byte is invented when the initialization write is absent. -/
def read (log : List MemoryEntry) (r : Region) : Option Bytes :=
  (gather log r).bind fun hits => hits.mapM (fun hit => byteAt hit.entry hit.address)

private def widen {log : List MemoryEntry} (e : Fin log.length) (hit : Hit (log.take e.val)) : Fin log.length :=
  ⟨hit.index.val,Nat.lt_trans (Nat.lt_of_lt_of_le hit.index.isLt (List.length_take_le _ _)) e.isLt⟩

private def prior (log : List MemoryEntry) (e : Fin log.length) (r : Region) :=
  ((gather (log.take e.val) r).getD []).map (widen e)

/-- A read-modify-write observes the prefix strictly before itself.
Writes without a read component and non-memory events have no sources. -/
def sources (log : List MemoryEntry) (e : Fin log.length) : List (Fin log.length) :=
  match log[e].event with
  | .read r .. | .rmw r .. => prior log e r
  | _ => []

private theorem traverse {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) a, xs[i]? = some a →
      ∃ b, ys[i]? = some b ∧ f a = some b := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨res,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨len,tail⟩ := ih rest
    refine ⟨by simp [len],?_⟩
    intro i a atIndex
    cases i with
    | zero => cases atIndex; exact ⟨y,rfl,first⟩
    | succ i => exact tail i a atIndex

variable {log : List MemoryEntry} {r : Region} {bs : Bytes} {i : Nat}
    {e w : Fin log.length}

private theorem gathered {hits : List (Hit log)} (ok : gather log r = some hits) :
    hits.length = r.size ∧ ∀ i, i < r.size →
      ∃ hit, hits[i]? = some hit ∧
        Latest log r.block (r.start+i) hit.index.val hit.entry ∧ hit.address = r.start+i := by
  unfold gather at ok
  obtain ⟨len,all⟩ := traverse ok
  refine ⟨len.trans List.length_range,?_⟩
  intro i lt
  obtain ⟨hit,found,chosen⟩ := all i i (List.getElem?_range lt)
  exact ⟨hit,found,find_hit chosen⟩

theorem read_length (ok : read log r = some bs) : bs.length = r.size := by
  obtain ⟨_,got,bytes⟩ := Option.bind_eq_some_iff.mp ok
  exact (traverse bytes).1.trans (gathered got).1

theorem read_at (ok : read log r = some bs) (lt : i < r.size) :
    ∃ w : Fin log.length, Latest log r.block (r.start+i) w.val log[w] ∧
      bs[i]? = byteAt log[w] (r.start+i) := by
  obtain ⟨_,got,bytes⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨hit,index,latest,addr⟩ := (gathered got).2 i lt
  obtain ⟨b,byte,eq⟩ := (traverse bytes).2 _ _ index
  have same : log[hit.index] = hit.entry := Option.some.inj
    ((List.getElem?_eq_getElem hit.index.isLt).symm.trans latest.found)
  refine ⟨hit.index,?_,?_⟩
  · rw [same]; exact latest
  · rw [same,← addr,byte]; exact eq.symm

private theorem source_eq (reads : log[e].event.reads) (region : log[e].event.region = some r) :
    sources log e = prior log e r := by
  unfold sources
  cases h : log[e].event <;> rw [h] at reads region <;> cases reads <;> cases region <;> rfl

private theorem widen_found {hit : Hit (log.take e.val)}
    (loc : (log.take e.val)[hit.index.val]? = some hit.entry) :
    hit.index.val < e.val ∧ log[widen e hit] = hit.entry := by
  have earlier : hit.index.val < e.val :=
    Nat.lt_of_lt_of_le hit.index.isLt (List.length_take_le _ _)
  rw [List.getElem?_take_of_lt earlier] at loc
  exact ⟨earlier,Option.some.inj ((List.getElem?_eq_getElem (widen e hit).isLt).symm.trans loc)⟩

/-- The actual contributing occurrence is always earlier, is on the
requested block, and has no later covering write to that byte in the
prefix. A nonempty result has the complete requested width. -/
theorem source_at (reads : log[e].event.reads) (region : log[e].event.region = some r)
    (index : (sources log e)[i]? = some w) :
    i < r.size ∧ (sources log e).length = r.size ∧ w.val < e.val ∧
    WritesAt log[w] r.block (r.start+i) ∧
    ∀ v : Fin log.length, v.val < e.val → WritesAt log[v] r.block (r.start+i) → v.val ≤ w.val := by
  rw [source_eq reads region,prior] at index ⊢
  cases got : gather (log.take e.val) r with
  | none => simp [got] at index
  | some hits =>
    rw [got,Option.getD_some,List.getElem?_map] at index
    obtain ⟨hit,found,rfl⟩ := Option.map_eq_some_iff.mp index
    obtain ⟨len,all⟩ := gathered got
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
    have bound := Nat.lt_of_lt_of_eq lt len
    obtain ⟨other,pos,latest,_⟩ := all i bound
    cases Option.some.inj (pos.symm.trans found)
    obtain ⟨earlier,same⟩ := widen_found (e := e) (hit := hit) latest.found
    refine ⟨bound,by simp [len],earlier,by rw [same]; exact latest.writes,?_⟩
    intro v before writes
    exact latest.newest v.val log[v] (by rw [List.getElem?_take_of_lt before]
                                         exact List.getElem?_eq_getElem v.isLt) writes

/-- Computing the read during execution and computing its sources from
a later, extended log agree byte for byte. -/
theorem read_sources (reads : log[e].event.reads) (region : log[e].event.region = some r)
    (ok : read (log.take e.val) r = some bs) :
    (sources log e).length = r.size ∧
    ∀ i w, (sources log e)[i]? = some w → bs[i]? = byteAt log[w] (r.start+i) := by
  obtain ⟨hits,got,bytes⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨len,all⟩ := gathered got
  have src : sources log e = hits.map (widen e) := by
    rw [source_eq reads region,prior,got]; rfl
  rw [src]
  refine ⟨by simp [len],?_⟩
  intro i w index
  rw [List.getElem?_map] at index
  obtain ⟨hit,found,rfl⟩ := Option.map_eq_some_iff.mp index
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨other,pos,latest,addr⟩ := all i (Nat.lt_of_lt_of_eq lt len)
  cases Option.some.inj (pos.symm.trans found)
  obtain ⟨b,byte,eq⟩ := (traverse bytes).2 _ _ pos
  obtain ⟨_,same⟩ := widen_found (e := e) (hit := hit) latest.found
  rw [same,← addr,byte]; exact eq.symm

/-- The selected byte is the memory model's produced byte, including
the result of applying the modify function to the recorded read bytes. -/
theorem byteAt_execution {x : Execution E} {m : MemoryEntry} {w : E}
    (matchEvent : m.matchesEvent x w) (addr : Nat) :
    byteAt m addr = x.atAddress w addr := by
  obtain ⟨event,chosen⟩ := matchEvent
  unfold Execution.atAddress Execution.produced byteAt
  rw [event]
  cases h : m.event <;> try rfl
  all_goals
    rw [chosen (by rw [h]; trivial)]; rfl

end Ecma262.Runtime.Runner.Propose
