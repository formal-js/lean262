module

public import Ecma262.Runtime.Sharing.Payload
public import Ecma262.Runtime.Sharing.Frame

@[expose] public section

namespace Ecma262.Runtime.Sharing
open Memory

/-- Host annotations are interspersed with operational memory events.
Only the host knows which shared reference was sent or received. -/
inductive Mark where
  | operation (entry : MemoryEntry)
  | send (msg : Payload)
  | receive (msg : Payload)

def Mark.entry : Mark → MemoryEntry
  | .operation m => m
  | .send _ | .receive _ => ⟨.host,[]⟩

def Mark.localEntry : Mark → Option MemoryEntry
  | .operation m => some m
  | _ => none

/-- A finite sequence of evaluations interleaved with a host's sharing
steps. Host actions do not modify the local memory-event indices used by
the growth and waiter algorithms. This host selects a fresh receiving
wrapper and retains all aliases held by the sender. -/
inductive Session (δ : Dispatch) : Heap → Heap → List Mark → (Nat → Prop) → Prop where
  | start : Session δ h h [] (fun _ => False)
  | run (earlier : Session δ h k ms made) (step : Runs δ k p final out)
      (delta : final.memoryEvents = k.memoryEvents ++ events) :
      Session δ h final (ms ++ events.map Mark.operation)
        (fun b => made b ∨ k.sharedBlocks b = none ∧ (final.sharedBlocks b).isSome = true)
  | send (earlier : Session δ h k ms made) (available : msg.Available k obj) :
      Session δ h k (ms ++ [.send msg]) made
  | receive (earlier : Session δ h k ms made) (consistent : msg.Compatible k)
      (fresh : k.objects obj = none) (localRealm : k.realms realm.identity = some realm)
      (owner : realm.agentSignifier = δ.host.agentSignifier) :
      Session δ h (msg.install k obj realm.sharedArrayBufferProto) (ms ++ [.receive msg]) made

namespace Session
variable {δ : Dispatch} {h k final : Heap} {ms : List Mark} {made : Nat → Prop}

theorem extend (earlier : Session δ h k ms made) (run : Runs δ k p final out) :
    ∃ events : List MemoryEntry, Session δ h final (ms ++ events.map Mark.operation)
      (fun b => made b ∨ k.sharedBlocks b = none ∧ (final.sharedBlocks b).isSome = true) := by
  obtain ⟨added,eq,_⟩ := (Advances.runtime run).suffix
  exact ⟨added,.run earlier run eq⟩

theorem retains (s : Session δ h final ms made) (present : h.sharedBlocks b = some n) :
    final.sharedBlocks b = some n := by
  induction s with
  | start => exact present
  | run _ run _ ih => exact (Advances.runtime run).kept _ _ ih
  | send _ _ ih => exact ih
  | receive _ ok _ _ _ ih => exact Payload.old_block ok ih

theorem projection (s : Session δ h final ms made) :
    final.memoryEvents = h.memoryEvents ++ ms.filterMap Mark.localEntry := by
  induction s with
  | start => simp
  | run _ _ delta ih =>
    rw [delta,ih,List.filterMap_append,List.append_assoc]
    simp [List.filterMap_map,Function.comp_def,Mark.localEntry]
  | send _ _ ih | receive _ _ _ _ _ ih =>
    rw [List.filterMap_append]; exact ih.trans (by rw [show List.filterMap Mark.localEntry [_] = [] by rfl,List.append_nil])

theorem clean (s : Session δ h final ms made) :
    ∀ m, Mark.operation m ∈ ms → m.event ≠ .host := by
  induction s with
  | start => simp
  | run _ run delta ih =>
    obtain ⟨added,eq,ok⟩ := (Advances.runtime run).suffix
    cases List.append_cancel_left (eq.symm.trans delta)
    intro m mem
    rcases List.mem_append.mp mem with earlier|latest
    · exact ih m earlier
    obtain ⟨_,h,same⟩ := List.mem_map.mp latest
    cases same
    exact ok _ h
  | send _ _ ih | receive _ _ _ _ _ ih => simpa using ih

theorem published (s : Session δ h final ms made) (mem : Mark.send msg ∈ ms) :
    msg.Holds final := by
  induction s with
  | start => contradiction
  | run _ run _ ih =>
    rcases List.mem_append.mp mem with prior|steps
    · exact fun i n eq => (Advances.runtime run).kept i n (ih prior i n eq)
    simp at steps
  | send _ ok ih =>
    rcases List.mem_append.mp mem with prior|now
    · exact ih prior
    cases List.mem_singleton.mp now
    exact ok.1
  | receive _ ok _ _ _ ih =>
    simp at mem
    exact fun i n eq => Payload.old_block ok (ih mem i n eq)

theorem acquired (s : Session δ h final ms made) (mem : Mark.receive msg ∈ ms) :
    msg.Holds final := by
  induction s with
  | start => contradiction
  | run _ run _ ih =>
    rcases List.mem_append.mp mem with prior|steps
    · exact fun i n eq => (Advances.runtime run).kept i n (ih prior i n eq)
    simp at steps
  | send _ _ ih => exact ih (by simpa using mem)
  | receive _ ok _ _ _ ih =>
    rcases List.mem_append.mp mem with prior|now
    · exact fun i n eq => Payload.old_block ok (ih prior i n eq)
    cases List.mem_singleton.mp now
    exact (Payload.available _ _ _ _).1

end Session
end Ecma262.Runtime.Sharing
