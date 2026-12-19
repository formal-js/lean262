module

public import Ecma262.Runtime.BlockExecution.Steps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.BlockExecution

/-- Every execution constructed using the first n identities leaves the
remaining identities available. No infinitude or finiteness assumption on
the rest of the heap is involved. -/
def Budget (stmt : Statement) (n : Nat) : Prop :=
  ∀ (δ : Dispatch) (h : Heap) (ids : List EnvId), h.contexts ≠ [] →
    Reserved h ids → n ≤ ids.length →
    ∃ final, Runs δ h stmt final (.ok (.normal none)) ∧ Preserved h final ∧
      Reserved final (ids.drop n)

variable {r : Realm} {h final : Heap} {stmt : Statement} {items : List Statement}
    {n m : Nat}

theorem empty_budget : Budget emptyStatement 0 :=
  fun _ h _ _ held _ => ⟨h,.done,.refl,held⟩

theorem sequence_budget (first : Budget stmt n) (later : Budget (sequence items) m) :
    Budget (sequence (stmt :: items)) (n + m) := by
  intro δ h ids active held size
  obtain ⟨mid,left,allocated,remaining⟩ := first δ h ids active held (by omega)
  obtain ⟨final,right,more,rest⟩ := later δ mid (ids.drop n) (by rwa [allocated.contexts])
    remaining (by rw [List.length_drop]; omega)
  exact ⟨final,sequence_cons left right,allocated.trans more,by rwa [List.drop_drop] at rest⟩

theorem block_budget (body : Budget (sequence (stmt :: items)) n) (r : Realm)
    (legacy : Bool) (waitFor : Option AwaitOp) :
    Budget (blockStatement r [] (stmt :: items) legacy waitFor) (n + 1) := by
  intro δ h ids active held size
  cases ids with
  | nil => simp at size
  | cons i ids =>
    cases stack : h.contexts with
    | nil => contradiction
    | cons ctx rest =>
      have fresh := held.free i (.head _)
      have inner : Reserved (enter h ctx rest i) ids := (held.tail ctx.lexical).reframe _
      obtain ⟨final,run,kept,left⟩ := body δ _ ids (by simp [enter]) inner
        (by simpa using size)
      refine ⟨_,block_cons stack fresh run kept,?_,left.reframe _⟩
      have outer := kept.reframe h.contexts
      rw [← stack]
      exact Preserved.trans (.alloc .refl fresh ctx.lexical) outer

private theorem sequence_finite (all : ∀ x ∈ items, ∃ n, Budget x n) :
    ∃ n, Budget (sequence items) n := by
  induction items with
  | nil => exact ⟨0,empty_budget⟩
  | cons stmt rest ih =>
    obtain ⟨n,first⟩ := all stmt (.head _)
    obtain ⟨m,later⟩ := ih (fun x mem => all x (.tail _ mem))
    exact ⟨n + m,sequence_budget first later⟩

/-- The finite supply needed by a sequence adds across each child.
An empty block takes zero slots, and a nonempty block adds one. -/
theorem Quiet.finite (code : Quiet r stmt) : ∃ n, Budget stmt n := by
  induction code with
  | empty => exact ⟨0,empty_budget⟩
  | seq _ _ ih => exact sequence_finite ih
  | block items _ ih =>
    cases items with
    | nil => exact ⟨0,empty_budget⟩
    | cons stmt rest =>
      obtain ⟨n,inside⟩ := sequence_finite ih
      exact ⟨n + 1,block_budget inside r false (some (await r))⟩

theorem Quiet.run (code : Quiet r stmt) (δ : Dispatch) (active : h.contexts ≠ [])
    (fresh : Supply h) :
    ∃ final, Runs δ h stmt final (.ok (.normal none)) ∧ Preserved h final := by
  obtain ⟨n,plan⟩ := code.finite
  obtain ⟨ids,size,held⟩ := fresh.reserve n
  obtain ⟨final,run,kept,_⟩ := plan δ h ids active held (by omega)
  exact ⟨final,run,kept⟩

end Ecma262.Runtime.BlockExecution
