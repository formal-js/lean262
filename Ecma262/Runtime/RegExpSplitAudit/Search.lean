module

public import Ecma262.Runtime.RegExpSplitAudit.Captures

@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords OperatorsAudit RegExpReplaceAudit
open RegExpSymbolFn (SplitState splitStep readIndex)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {δ : Dispatch} {r : Realm} {splitter a : ObjectId} {s : JSString}
    {unicode : Bool} {limit : Nat} {st more : SplitState} {h z : Heap}

def skip (s : JSString) (unicode : Bool) (st : SplitState) : SplitState :=
  {st with search := if unicode && pairAt s st.search then st.search+2 else st.search+1}

abbrev Result := SplitState ⊕ Unit

/-- The separator precedes the read of the capture count. The actual
substring endpoint is the search position, not the new lastIndex. -/
def emit (δ : Dispatch) (r : Realm) (obj a : ObjectId) (s : JSString)
    (limit : Nat) (st : SplitState) (stop : Nat) : Effect Result :=
  followed (push δ a st.count (.string (StringFn.interval s st.lastEnd st.search))) fun _ =>
    if st.count+1 = limit then success (.inr ())
    else followed (captures δ r obj a (st.count+1) limit) fun count =>
      if count = limit then success (.inr ())
      else success (.inl ⟨stop,stop,count⟩)

def step (δ : Dispatch) (r : Realm) (splitter a : ObjectId) (s : JSString)
    (unicode : Bool) (limit : Nat) (st : SplitState) : Effect Result :=
  if st.search ≥ s.val.length then
    followed (push δ a st.count (.string (StringFn.interval s st.lastEnd s.val.length))) fun _ =>
      success (.inr ())
  else followed (writeIndex δ splitter (Number.ofInt st.search)) fun _ =>
    followed (execute δ r splitter s) fun
    | none => success (.inl (skip s unicode st))
    | some obj => followed (readLength δ r splitter (key "lastIndex")) fun result =>
      let stop := min result s.val.length
      if stop = st.lastEnd then success (.inl (skip s unicode st))
      else emit δ r obj a s limit st stop

theorem run_step : run δ (splitStep r splitter a s unicode limit st) =
    step δ r splitter a s unicode limit st := by
  unfold splitStep step
  split
  · simp only [Bind.bind,pure,run_bind,run_push,run_done]
  simp only [Bind.bind,pure]
  rw [run_bind,run_set]
  congr 1; funext _
  rw [run_bind,run_execute]
  congr 1; funext m
  cases m with
  | none => simp only [advance,run_done,skip]
  | some obj =>
    simp only [readIndex,readLength,readKey,Runtime.get,toLength,Program.bind_assoc,
      Bind.bind,pure,run_bind,run_invoke,run_coercion,run_done,coercion_bind,coercion,
      followed_assoc,followed_success,length_bits,advance,skip,run_if,emit,run_push,run_captures]

theorem run_search : run δ (Program.repeatFrom {} (splitStep r splitter a s unicode limit)) =
    Loop (step δ r splitter a s unicode limit) {} := by
  simp only [run_loop,run_step]

def Safe (s : JSString) (limit : Nat) (st : SplitState) : Prop :=
  st.lastEnd ≤ st.search ∧ st.search ≤ s.val.length ∧ st.count < limit

/-- An adversarial species/exec may set lastIndex backwards. Each such
restart consumes a position in the output, even with no capture values. -/
def remaining (s : JSString) (limit : Nat) (st : SplitState) :=
  (limit - st.count) * (s.val.length + 1) + (s.val.length - st.search)

theorem skip_progress (safe : Safe s limit st) (lt : st.search < s.val.length) :
    Safe s limit (skip s unicode st) ∧
      remaining s limit (skip s unicode st) < remaining s limit st := by
  unfold Safe at safe
  simp only [skip, Safe, remaining]
  split
  · rename_i pair
    have atPair := ((Bool.and_eq_true _ _).mp pair).2
    unfold pairAt at atPair
    split at atPair <;> first | contradiction | omega
  · omega

theorem emit_progress {stop : Nat} {obj : ObjectId}
    (safe : Safe s limit st) (bounded : stop ≤ s.val.length)
    (ok : emit δ r obj a s limit st stop h z (.ok (.inl more))) :
    Safe s limit more ∧ remaining s limit more < remaining s limit st := by
  obtain ⟨_,_,_,tail⟩ := followed_ok.mp ok
  split at tail
  · cases tail.2
  rename_i neq
  obtain ⟨_,count,ran,tail⟩ := followed_ok.mp tail
  have space : st.count+1 < limit := by have := safe.2.2; omega
  obtain ⟨lo,hi,_⟩ := capture_count space ran
  split at tail
  · cases tail.2
  have eq := Sum.inl.inj (Except.ok.inj tail.2)
  subst more
  have smaller := Nat.mul_le_mul_right (s.val.length+1)
    (show limit - count + 1 ≤ limit - st.count by omega)
  rw [Nat.succ_mul] at smaller
  simp only [Safe,remaining]
  omega

theorem progress (safe : Safe s limit st)
    (ok : step δ r splitter a s unicode limit st h z (.ok (.inl more))) :
    Safe s limit more ∧ remaining s limit more < remaining s limit st := by
  unfold step at ok
  split at ok
  · obtain ⟨_,_,_,_,last⟩ := followed_ok.mp ok
    cases last
  rename_i lt
  obtain ⟨_,_,_,attempt⟩ := followed_ok.mp ok
  obtain ⟨_,matched,_,tail⟩ := followed_ok.mp attempt
  cases matched with
  | none =>
    have eq := Sum.inl.inj (Except.ok.inj tail.2)
    subst more
    exact skip_progress safe (by omega)
  | some obj =>
    obtain ⟨_,stop,_,final⟩ := followed_ok.mp tail
    split at final
    · have eq := Sum.inl.inj (Except.ok.inj final.2)
      subst more
      exact skip_progress safe (by omega)
    exact emit_progress safe (Nat.min_le_right _ _) final

/-- Reachable continuations of the search, regardless of custom matcher
behaviour. Execution time of user callbacks is not included. -/
inductive Prefix (δ : Dispatch) (r : Realm) (splitter a : ObjectId) (s : JSString)
    (unicode : Bool) (limit : Nat) (h : Heap) : Nat → SplitState → Heap → Prop
  | initial : Prefix δ r splitter a s unicode limit h 0 {} h
  | next {i : Nat} {st more : SplitState} {mid z : Heap} (pre : Prefix δ r splitter a s unicode limit h i st mid)
      (ran : step δ r splitter a s unicode limit st mid z (.ok (.inl more))) :
      Prefix δ r splitter a s unicode limit h (i+1) more z

theorem bounded_prefix {i : Nat} (pos : 0 < limit) (bound : limit < 2^32)
    (pre : Prefix δ r splitter a s unicode limit h i st z) :
    Safe s limit st ∧ st.search < 2^53 ∧ st.count < 2^32-1 ∧
    i + remaining s limit st ≤ limit * (s.val.length+1) + s.val.length := by
  induction pre with
  | initial =>
    have := s.property
    simp only [Safe,remaining,Nat.sub_zero,Nat.zero_add]
    omega
  | next pre ran ih =>
    obtain ⟨more,lt⟩ := progress ih.1 ran
    exact ⟨more,Nat.lt_of_le_of_lt more.2.1 s.property,by have := more.2.2; omega,by omega⟩

end Ecma262.Runtime.RegExpSplitAudit
