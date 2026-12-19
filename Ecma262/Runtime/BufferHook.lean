module

public import Ecma262.Runtime.History
public import Ecma262.Runtime.ArrayBuffer
public import Ecma262.Runtime.MemoryTrace

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BufferHook
variable {δ : Dispatch} {h h' : Heap}

def Evidence (δ : Dispatch) (h h' : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _, .resizeBuffer o n, out =>
    Runs δ h (δ.host.resizeBuffer o n) h' out ∧ Resize o n h h' out
  | _, .growBuffer o n, out =>
    ∃ next, Runs δ h (δ.host.growBuffer o n) next out ∧ Grow δ.host.agent.littleEndian o n h next out h'
  | _, _, _ => True

private theorem evidence {cmd : Command α} (ex : Executes δ h cmd h' out) :
    Evidence δ h h' cmd out := by
  cases ex <;> try exact True.intro
  case resizeBuffer run allowed => exact ⟨run,allowed⟩
  case growBuffer run allowed => exact ⟨_,run,allowed⟩

theorem resize_iff :
    Runs δ h (hostResizeArrayBuffer o n) h' out ↔
      Runs δ h (δ.host.resizeBuffer o n) h' out ∧ Resize o n h h' out := by
  constructor
  · intro r
    cases r with
    | step cmd tail => cases tail; exact evidence cmd
  · exact fun ⟨r,ok⟩ => .step (.resizeBuffer r ok) .done

theorem grow_iff :
    Runs δ h (hostGrowSharedArrayBuffer o n) h' out ↔
      ∃ next, Runs δ h (δ.host.growBuffer o n) next out ∧ Grow δ.host.agent.littleEndian o n h next out h' := by
  constructor
  · intro r
    cases r with
    | step cmd tail => cases tail; exact evidence cmd
  · exact fun ⟨_,r,ok⟩ => .step (.growBuffer r ok) .done

theorem unhandled (present : slots h o = some b) (attached : b.detached = false) :
    Resize o n h h (.ok false) :=
  ⟨True.intro,rfl,b,present,attached,by simp⟩

theorem default_resize (present : slots h o = some b) (attached : b.detached = false)
    (standard : δ.host.resizeBuffer o n = .done false) :
    Runs δ h (hostResizeArrayBuffer o n) h' out ↔ h' = h ∧ out = .ok false := by
  rw [resize_iff,standard]
  constructor
  · rintro ⟨r,_⟩; cases r; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨.done,unhandled present attached⟩

theorem default_grow (standard : δ.host.growBuffer o n = .done false) :
    Runs δ h (hostGrowSharedArrayBuffer o n) h' out ↔ h' = h ∧ out = .ok false := by
  rw [grow_iff,standard]
  constructor
  · rintro ⟨_,r,g⟩
    cases r
    cases g with
    | fallback => exact ⟨rfl,rfl⟩
    | observed _ _ _ _ kind => simp at kind
  · rintro ⟨rfl,rfl⟩; exact ⟨_,.done,.fallback⟩

theorem resize_handled (run : Runs δ h (hostResizeArrayBuffer o n) h' (.ok true)) :
    h'.detachments o = h.detachments o ∧
    ∃ b, slots h' o = some b ∧ b.detached = false ∧ b.byteLength = n := by
  have ok := (resize_iff.mp run).2
  obtain ⟨b,p,d,eq⟩ := ok.attached
  exact ⟨ok.unchanged,b,p,d,eq rfl⟩

theorem grow_handled (run : Runs δ h (hostGrowSharedArrayBuffer o n) h' (.ok true)) :
    ∃ b block cap i m, slots h o = some b ∧ b.byteLengthBlock = some (.shared block 8) ∧
      b.maxByteLength = some cap ∧ n ≤ cap ∧ h.memoryEvents.length ≤ i ∧
      h'.memoryEvents[i]? = some m ∧ GrowthCall.installs block (encodeLength n δ.host.agent.littleEndian) m ∧
      GrowthCall.mk block n h.memoryEvents.length h'.memoryEvents.length (some i) ∈ h'.growthCalls := by
  obtain ⟨_,_,g⟩ := grow_iff.mp run
  cases g with
  | @observed b block cap _ idx slot data maximum fits _ update =>
    cases idx with
    | none => exact False.elim (update rfl)
    | some i =>
      obtain ⟨_,lt,m,atEvent,wrote⟩ := update
      exact ⟨b,block,cap,i,m,slot,data,maximum,fits,lt,atEvent,wrote,.head _⟩

/-- The hook itself must enforce the upper bound on every completion
except unhandled. It cannot defer checking to the caller after success. -/
theorem grow_too_large (run : Runs δ h (hostGrowSharedArrayBuffer o n) h' out)
    (slot : slots h o = some b) (cap : b.maxByteLength = some maximum)
    (large : maximum < n) :
    out = .ok false ∨ out = .error (.fault .rangeError) := by
  obtain ⟨_,_,g⟩ := grow_iff.mp run
  cases g with
  | fallback => exact .inl rfl
  | rangeError => exact .inr rfl
  | observed found _ upper fits =>
    rw [slot] at found
    cases found
    rw [cap] at upper
    cases upper
    omega

/-- A single admissible sequential order must place any smaller
successful grow before a larger one on the same length block. -/
theorem racing {E} {x : Memory.Execution E} {runs logs}
    (valid : Growth.Valid x runs logs)
    (a : runs i = some r) (b : runs j = some s)
    (left : l ∈ r.finish.growthCalls) (right : k ∈ s.finish.growthCalls)
    (block : l.block = k.block)
    (platform : r.dispatch.host.agent.littleEndian = s.dispatch.host.agent.littleEndian)
    (small : l.requested < k.requested)
    (u : l.update = some p) (v : k.update = some q) :
    ∃ mo e f, x.memoryOrder mo ∧ x.agent e = i ∧ x.agent f = j ∧
      Growth.position x logs e = p ∧ Growth.position x logs f = q ∧ mo e f := by
  obtain ⟨mo,order,joint⟩ := valid
  have leftObs := joint i r a l left
  have rightObs := joint j s b k right
  obtain ⟨_,_,_,_,_,first⟩ := leftObs.inBounds
  obtain ⟨_,_,_,_,_,second⟩ := rightObs.inBounds
  obtain ⟨e,agentE,idxE,writeE,_⟩ := first p u
  obtain ⟨f,agentF,idxF,writeF,_⟩ := second q v
  rw [← block,← platform] at writeF
  have distinct : e ≠ f := by
    rintro rfl
    rw [writeE] at writeF
    exact (Nat.ne_of_lt small) (Option.some.inj writeF)
  refine ⟨mo,e,f,order,agentE,agentF,idxE,idxF,?_⟩
  exact (order.1.2 e f distinct).resolve_right fun back =>
    Nat.not_le_of_lt small (leftObs.increasing f e _ _ writeF writeE back)

/-- Later host code and arbitrary intervening program steps preserve the
exact event occurrence, its payload, and its associated call record. -/
theorem grow_retained (run : Runs δ h (hostGrowSharedArrayBuffer o n) h' (.ok true))
    {p : Program α} (later : Runs δ' h' p final out) :
    ∃ b block cap i m, slots h o = some b ∧ b.byteLengthBlock = some (.shared block 8) ∧
      b.maxByteLength = some cap ∧ n ≤ cap ∧ h.memoryEvents.length ≤ i ∧
      final.memoryEvents[i]? = some m ∧ GrowthCall.installs block (encodeLength n δ.host.agent.littleEndian) m ∧
      GrowthCall.mk block n h.memoryEvents.length h'.memoryEvents.length (some i) ∈ final.growthCalls := by
  obtain ⟨b,block,cap,i,m,slot,data,bound,fits,lt,atEvent,wrote,mem⟩ := grow_handled run
  refine ⟨b,block,cap,i,m,slot,data,bound,fits,lt,?_,wrote,later.history.calls.subset mem⟩
  obtain ⟨more,eq⟩ := later.history.events
  change h'.memoryEvents ++ more = final.memoryEvents at eq
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atEvent).choose]
  exact atEvent

end Ecma262.Runtime.BufferHook
