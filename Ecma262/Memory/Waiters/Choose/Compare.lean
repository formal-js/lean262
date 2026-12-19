module

public import Ecma262.Memory.Waiters

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Memory.Waiters

private def utc (n : Int) : Decidable (∃ t : Date.Time, t.val = n) :=
  decidable_of_iff (-8640000000000000 ≤ n ∧ n ≤ 8640000000000000)
    ⟨fun bound => ⟨⟨n,bound⟩,rfl⟩,fun ⟨t,h⟩ => h ▸ t.property⟩

/-- The raw remove primitive has a Step but cannot be used directly as
an agent's protocol operation. The timeout jobs check UTC's full domain. -/
def decProtocol (a : Agent) (op : Op α) : Decidable (Op.protocol a op) := by
  cases op
  case resume key w now => cases now <;> first | exact isTrue trivial | exact utc _
  case expire => exact utc _
  all_goals simp only [Op.protocol]; infer_instance

namespace Choose

def due (deadline : Deadline) (now : Int) : Decidable (Deadline.due deadline now) := by
  cases deadline <;> simp only [Deadline.due] <;> infer_instance

def fresh (s : State) (a : Agent) (i : Nat) : Decidable (s.Fresh a i) := by
  unfold State.Fresh
  infer_instance

def empty (xs : List α) : Decidable (xs = []) :=
  match xs with
  | [] => isTrue rfl
  | _ :: _ => isFalse (by simp)

def absent (x : Option α) : Decidable (x = none) :=
  match x with
  | none => isTrue rfl
  | some _ => isFalse (by simp)

def held (s : State) (a : Agent) (k : Key) : Decidable (s.Held a k) := by
  letI := absent (s.sleeping a)
  unfold State.Held
  infer_instance

def wake (sl : Sleeping) (now : Option Int) : Decidable (Wake sl now) :=
  match now with
  | none => decidable_of_iff (sl.notified = true)
      ⟨Wake.notification,fun w => by cases w; assumption⟩
  | some t =>
    letI := due sl.record.timeoutTime t
    decidable_of_iff (sl.notified = false ∧ Deadline.due sl.record.timeoutTime t)
      ⟨fun h => .timeout h.1 h.2,fun w => by cases w; constructor <;> assumption⟩

/-- Only the record supplied in the operation needs a known deadline.
No hypothesis is imposed on the cluster's stored padding functions. -/
def integral : Deadline → Prop
  | none => True
  | some t => t.fraction.nonzero = false

def covered : Op α → Prop
  | .remove _ w | .contains _ w | .expire _ w _ | .notify _ w | .suspend _ w | .resume _ w _ =>
    integral w.timeoutTime
  | _ => True

theorem fraction_zero {x : Fraction} (clear : x.nonzero = false) : x = .zero := by
  have bits : x.bitAt = fun _ => false := by
    funext i
    cases value : x.bitAt i
    · rfl
    · have nonzero := x.positive.mpr ⟨i,value⟩
      rw [clear] at nonzero
      contradiction
  cases x
  simp only at bits clear
  subst_vars
  rfl

/-- An unresolved comparison carries a proof that the advertised
domain was exceeded. It never amounts to a negative equality test. -/
inductive Test (known p : Prop) where
  | decided (answer : Decidable p)
  | unknown (outside : ¬known)

def Test.map (t : Test known p) (equiv : p ↔ q) : Test known q :=
  match t with
  | .decided answer =>
    letI := answer
    .decided (decidable_of_iff p equiv)
  | .unknown h => .unknown h

def deadlineTest (x y : Deadline) : Test (integral x) (x = y) :=
  match x,y with
  | none,none => .decided (isTrue rfl)
  | none,some _ | some _,none => .decided (isFalse (by simp))
  | some t,some u =>
    if halves : t.halves = u.halves then
      if nz : t.fraction.nonzero = u.fraction.nonzero then
        if zero : t.fraction.nonzero = false then
          .decided (isTrue (by
            have same := (fraction_zero zero).trans (fraction_zero (nz.symm.trans zero)).symm
            cases t; cases u
            simp only at halves same
            subst_vars
            rfl))
        else .unknown zero
      else .decided (isFalse (fun eq => nz (by cases eq; rfl)))
    else .decided (isFalse (fun eq => halves (by cases eq; rfl)))

theorem record_ext {x y : Record} (key : x.signature = y.signature)
    (result : x.result = y.result) (deadline : x.timeoutTime = y.timeoutTime) : x = y := by
  rcases x with ⟨a,_|⟨p,f,g⟩,tx,rx⟩ <;> rcases y with ⟨b,_|⟨q,h,i⟩,ty,ry⟩ <;>
    simp_all [Record.signature]

/-- Membership and notification require equality of the entire record,
including result and deadline. Signature equality alone suffices only
for the AddWaiter uniqueness check. -/
def recordTest (x y : Record) : Test (integral x.timeoutTime) (x = y) :=
  if key : x.signature = y.signature then
    if result : x.result = y.result then
      (deadlineTest x.timeoutTime y.timeoutTime).map
        ⟨record_ext key result,fun eq => congrArg Record.timeoutTime eq⟩
    else .decided (isFalse (fun eq => result (congrArg Record.result eq)))
  else .decided (isFalse (fun eq => key (congrArg Record.signature eq)))

def member (w : Record) : (ws : List Record) → Test (integral w.timeoutTime) (w ∈ ws)
  | [] => .decided (isFalse (by simp))
  | x::xs =>
    match recordTest w x with
    | .decided (.isTrue eq) => .decided (isTrue (List.mem_cons.mpr (.inl eq)))
    | .decided (.isFalse ne) => (member w xs).map (by simp [ne])
    | .unknown outside => .unknown outside

end Choose
end Ecma262.Memory.Waiters
