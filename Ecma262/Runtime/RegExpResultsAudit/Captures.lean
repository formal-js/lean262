module

public import Ecma262.Runtime.RegExpResultsAudit.Rows

@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

def emit (arr : ObjectId) (groups : Option ObjectId) (i : Nat) (selected : Name)
    (v : Value) : Recipe Unit :=
  match selected with
  | none => atIndex arr i v
  | some name => thenDo (atIndex arr i v) fun _ => named groups name v

def give (arr : ObjectId) (groups : Option ObjectId) (i : Nat) (selected : Name)
    (v : Value) : Program Unit :=
  match selected with
  | none => do createDataPropertyOrThrow arr (← indexKey i) v
  | some name => do
    createDataPropertyOrThrow arr (← indexKey i) v
    putGroup groups name v

theorem State.emit (st : State root arr groups n h) (ordinary : OrdinaryMethods δ)
    (arrays : Arrays δ) (lt : i < n) (v : Value) (name : Name)
    (can : ∀ x, name = some x → groups.isSome = true) :
    Sim δ h (give arr groups i name v) (emit arr groups i name v)
      (Maintained root arr groups n) := by
  cases name with
  | none => exact st.index arrays lt v
  | some s =>
    have law := (st.index arrays lt v).chain (q := putGroup groups s v)
      (l := named groups s v) (R := Maintained root arr groups n)
      fun _ _ (more : State root arr groups n _) => more.name ordinary (can s rfl) s v
    simp only [Bind.bind,Program.bind_assoc] at law
    exact law

def strings (s : JSString) (arr : ObjectId) (groups : Option ObjectId) :
    Nat → List Row → Recipe Unit
  | _,[] => immediate ()
  | i,x::xs => thenDo (emit arr groups i x.selected (captured s x.capture)) fun _ =>
      strings s arr groups (i+1) xs

/-- Expose the two mutable accumulators of the actual for-loop. -/
def remaining (s : JSString) (arr : ObjectId) (groups : Option ObjectId)
    (i : Nat) (rs : List Row) (before : List JSString) (rev : List Name) : Program (List Name) := do
  let mut matched := before
  let mut chosen := rev
  for ((capture,name),j) in ((rs.map Row.capture).zip (rs.map Row.name)).zipIdx i do
    let value ← match capture with
      | none => pure Value.undefined
      | some record => do pure (Value.string (← getMatchString s record))
    createDataPropertyOrThrow arr (← indexKey j) value
    let some (next,selected) := selectGroup matched name capture.isSome | return ← required none
    matched := next
    if let some text := selected then putGroup groups text value
    chosen := selected :: chosen
  return chosen.reverse

variable {xs rs : List Row} {seen : List JSString} {x : Row} {rev : List Name}

theorem remaining_cons (range : Range s x.capture)
    (eq : selectGroup seen x.name x.capture.isSome = some (step seen x.capture x.name,x.selected)) :
    remaining s arr groups i (x::xs) seen rev =
      Program.bind (give arr groups i x.selected (captured s x.capture)) (fun _ =>
        remaining s arr groups (i+1) xs (step seen x.capture x.name) (x.selected::rev)) := by
  obtain ⟨cap,nm,sel⟩ := x
  dsimp only at eq range
  cases cap with
  | none =>
    cases sel <;>
      simp only [remaining,List.map_cons,List.zip_cons_cons,List.zipIdx_cons,List.forIn_cons,
        eq,give,captured,Bind.bind,Program.bind_assoc] <;> rfl
  | some m =>
    have ok : matchBounds s m = true := decide_eq_true (range m rfl)
    cases sel <;>
      simp only [remaining,List.map_cons,List.zip_cons_cons,List.zipIdx_cons,List.forIn_cons,
        eq,give,captured,Bind.bind,Program.bind_assoc,getMatchString,ok,↓reduceIte] <;> rfl

theorem string_loop (st : State root arr groups n h) (ordinary : OrdinaryMethods δ)
    (arrays : Arrays δ) (flag : groups.isSome = has) (legal : Legal s has seen rs)
    (bound : i + rs.length ≤ n) :
    Sim δ h (remaining s arr groups i rs seen rev)
      (thenDo (strings s arr groups i rs) fun _ => immediate (rev.reverse ++ rs.map Row.selected))
      (fun m ns => State root arr groups n m ∧ ns = rev.reverse ++ rs.map Row.selected) := by
  induction legal generalizing i h rev with
  | nil =>
    rw [strings,left]
    simp only [List.map_nil,List.append_nil]
    exact Sim.done ⟨st,rfl⟩
  | @cons row more before valid eq _ ih =>
    rw [remaining_cons valid.1 eq,strings,assoc]
    have lt : i < n := by simp only [List.length_cons] at bound;omega
    refine (st.emit ordinary arrays lt _ row.selected
      (fun x e => flag.trans (valid.2 x e))).chain ?_
    intro m _ state
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons] using
      ih (i := i+1) (rev := row.selected::rev) state (by simp only [List.length_cons] at bound;omega)

theorem capture_loop (st : State root arr groups n h) (ordinary : OrdinaryMethods δ)
    (arrays : Arrays δ) (flag : groups.isSome = has) (legal : Legal s has [] rs)
    (bound : 1 + rs.length ≤ n) :
    Sim δ h (putCaptures s arr groups (rs.map Row.capture) (rs.map Row.name))
      (thenDo (strings s arr groups 1 rs) fun _ => immediate (rs.map Row.selected))
      (fun m ns => State root arr groups n m ∧ ns = rs.map Row.selected) := by
  have eq : putCaptures s arr groups (rs.map Row.capture) (rs.map Row.name) =
      remaining s arr groups 1 rs [] [] := by
    unfold putCaptures
    rw [ite_eq_left (by simp)]
    rfl
  rw [eq]
  exact string_loop (rev := []) st ordinary arrays flag legal bound

end Ecma262.Runtime.RegExpResultsAudit
