module

public import Ecma262.Runtime.ZipAudit.Close

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ZipAudit
open Zip

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Slots := List (Option IteratorRecord)

variable {r : Realm} {z : ZipState} {left right : Slots} {results : List Value}

/-- Ascending scan of one row. The first list records the occurrences
already visited. Under longest mode it may include null entries.
The second list contains the results in append order. -/
def scan (r : Realm) (z : ZipState) (left : Slots) (results : List Value) :
    Slots → Program Row
  | [] => do
    let out ← finishResults r z.keys results
    return some (out,{z with slots := left})
  | none :: rest => do
    let value ← required z.padding[left.length]?
    scan r z (left ++ [none]) (results ++ [value]) rest
  | some it :: rest => do
    let others := left.filterMap id ++ rest.filterMap id
    let (_,reply) ← it.stepValue r
    match reply with
    | .error e => iteratorCloseAll r others (.error e)
    | .ok (some value) => scan r z (left ++ [some it]) (results ++ [value]) rest
    | .ok none =>
      match z.mode with
      | .shortest => iteratorCloseAll r others (.ok none)
      | .strict =>
        if left.length = 0 then strictTail r others else mismatch r others
      | .longest =>
        if others.isEmpty then return none
        let value ← required z.padding[left.length]?
        scan r z (left ++ [none]) (results ++ [value]) rest

/-- Generalize only the accumulator state and the starting index of
the actual for-in loop so that the invariant can be proved by induction. -/
private def restOfRow (r : Realm) (z : ZipState) (i : Nat) (live : Slots)
    (results : List Value) (todo : Slots) : Program Row := do
  let mut live := live
  let mut results := results
  for (slot,i) in todo.zipIdx i do
    let some it := slot | do
      results := (← required z.padding[i]?) :: results
      continue
    let (_,reply) ← it.stepValue r
    match reply with
    | .ok (some v) => results := v :: results
    | .error e =>
      return ← iteratorCloseAll r ((live.set i none).filterMap id) (.error e)
    | .ok none =>
      live := live.set i none
      let remaining := live.filterMap id
      match z.mode with
      | .shortest => return ← iteratorCloseAll r remaining (.ok none)
      | .strict =>
        if i ≠ 0 then return ← mismatch r remaining
        return ← strictTail r remaining
      | .longest =>
        if remaining.isEmpty then return none
        results := (← required z.padding[i]?) :: results
  let out ← finishResults r z.keys results.reverse
  return some (out,{z with slots := live})

private theorem snoc (left right : Slots) (results : List Value)
    (slot : Option IteratorRecord) (v : Value) :
    restOfRow r z (left.length+1) (left ++ slot :: right) (v :: results.reverse) right =
      restOfRow r z (left ++ [slot]).length ((left ++ [slot]) ++ right)
        (results ++ [v]).reverse right := by simp

private theorem inactive :
    restOfRow r z left.length (left ++ none :: right) results.reverse (none :: right) =
    Program.bind (required z.padding[left.length]?) fun v =>
      restOfRow r z (left.length+1) (left ++ none :: right) (v :: results.reverse) right := by
  simp only [restOfRow,List.zipIdx_cons,List.forIn_cons,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  rfl

private theorem active (it : IteratorRecord) :
    restOfRow r z left.length (left ++ some it :: right) results.reverse (some it :: right) =
    Program.bind (it.stepValue r) fun reply =>
      let others := left.filterMap id ++ right.filterMap id
      match reply.2 with
      | .error e => iteratorCloseAll r others (.error e)
      | .ok (some v) =>
        restOfRow r z (left.length+1) (left ++ some it :: right) (v :: results.reverse) right
      | .ok none =>
        match z.mode with
        | .shortest => iteratorCloseAll r others (.ok none)
        | .strict =>
          if left.length = 0 then strictTail r others else mismatch r others
        | .longest =>
          if others.isEmpty then .done none else
            Program.bind (required z.padding[left.length]?) fun v =>
              restOfRow r z (left.length+1) (left ++ none :: right) (v :: results.reverse) right := by
  simp only [restOfRow,List.zipIdx_cons,List.forIn_cons,
    show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,Program.bind_assoc]
  congr 1
  funext answer
  rcases answer with ⟨rec,e|(_|v)⟩
  all_goals
    simp only [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,List.set_cons_zero,
      List.filterMap_append,List.filterMap_cons, id_eq,Program.bind_assoc]
  · apply bind_done
  · cases h : z.mode
    · rw [Program.bind_assoc]; apply bind_done
    · by_cases empty : (left.filterMap id ++ right.filterMap id).isEmpty = true <;>
        simp only [empty,Bool.false_eq_true,ite_false,ite_true,Program.bind_assoc] <;> rfl
    · by_cases n : left.length = 0 <;>
        simp only [n,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true,Program.bind_assoc] <;>
        apply bind_done
  · rfl

/-- The implementation keeps the row backwards and uses List.set at
the current index. Splitting the live list here proves that duplicate
iterator objects remain separate occurrences, and that any earlier
successful reads are still open when a later step throws. -/
private theorem forward :
    restOfRow r z left.length (left ++ right) results.reverse right =
      scan r z left results right := by
  induction right generalizing left results with
  | nil =>
    rw [List.append_nil]
    simp only [restOfRow,List.zipIdx_nil,List.forIn_nil,scan]
    change Program.bind (finishResults r z.keys results.reverse.reverse) _ = _
    rw [List.reverse_reverse]
    rfl
  | cons slot rest ih =>
    cases slot with
    | none =>
      rw [inactive,scan]
      congr 1
      funext v
      exact (snoc left rest results none v).trans ih
    | some it =>
      rw [active,scan]
      congr 1
      funext reply
      rcases reply with ⟨rec,e|(_|v)⟩
      · rfl
      · cases md : z.mode <;> simp only
        split
        · rfl
        · congr 1
          funext v
          exact (snoc left rest results none v).trans ih
      · exact (snoc left rest results (some it) v).trans ih

theorem step (r : Realm) (z : ZipState) :
    Zip.step r z = if z.slots.isEmpty then .done none else scan r z [] [] z.slots := by
  change (if z.slots.isEmpty then Program.done none else restOfRow r z 0 z.slots [] z.slots) = _
  split
  · rfl
  · exact forward (left := []) (results := []) (right := z.slots)

end Ecma262.Runtime.ZipAudit
