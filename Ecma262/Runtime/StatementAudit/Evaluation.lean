module

public import Ecma262.Runtime.GlobalAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open ReferenceRecords
open GlobalAudit (done_bind)

/-- Sequence in the direction of the grammar. The prefix may exit before
the appended statement is reached. -/
def next (last : Statement) : Completion → Statement
  | .normal v => last.bind fun result => .done (carry v result)
  | other => .done other

abbrev State := Option Completion × Option Value

private def step (item : Statement) (state : State) : Program (ForInStep State) := do
  let c := carry state.2 (← item)
  let .normal v := c | return .done (some c,state.2)
  return .yield (none,v)

private def finish : State → Statement
  | (some abrupt,_) => .done abrupt
  | (none,v) => .done (.normal v)

def loop (items : List Statement) (initial : Option Value) :=
  (forIn items (none,initial) step).bind finish

theorem start (items : List Statement) : sequence items = loop items none := by
  simp only [sequence,loop,Bind.bind,pure]
  congr 1
  funext s
  rcases s with ⟨(_|_),v⟩ <;> rfl

theorem cons (xs : List Statement) (x : Statement) (v : Option Value) :
    loop (x :: xs) v = x.bind fun c =>
      match carry v c with
      | .normal w => loop xs w
      | other => .done other := by
  simp only [loop,List.forIn_cons,step,Bind.bind,Program.bind_assoc]
  congr 1
  funext c
  cases carry v c <;> rfl

theorem snoc_loop (xs : List Statement) (last : Statement) (v : Option Value) :
    loop (xs ++ [last]) v = (loop xs v).bind (next last) := by
  induction xs generalizing v with
  | nil =>
    rw [List.nil_append,cons]
    change _ = next last (.normal v)
    rw [next]
    congr 1; funext c; cases carry v c <;> rfl
  | cons x xs ih =>
    rw [List.cons_append,cons,cons,Program.bind_assoc]
    congr 1; funext c
    cases carry v c
    · exact ih _
    all_goals rfl

theorem snoc (xs : List Statement) (last : Statement) :
    sequence (xs ++ [last]) = (sequence xs).bind (next last) := by
  rw [start,start,snoc_loop]

def after (δ : Dispatch) (last : Statement) : Completion → Effect Completion
  | .normal v => followed (run δ last) fun c => success (carry v c)
  | other => success other

theorem evaluate_more (δ : Dispatch) (xs : List Statement) (last : Statement) :
    run δ (sequence (xs ++ [last])) =
      followed (run δ (sequence xs)) (after δ last) := by
  rw [snoc,run_bind]
  congr 1
  funext c
  cases c
  · simp only [next,after,run_bind,run_done]
  all_goals exact run_done _

theorem one (x : Statement) : sequence [x] = x := by
  rw [start,cons]
  conv => rhs; rw [← GlobalAudit.right_unit x]
  congr 1; funext c; cases c <;> rfl

/-- Only a normal completion can admit another item. Track the actual
heaps, with the most recent nonempty value initially absent. -/
inductive Through (δ : Dispatch) : Heap → Option Value → List Statement → Heap → Option Value → Prop where
  | nil : Through δ h v [] h v
  | cons (item : Runs δ h x m (.ok (.normal w)))
      (more : Through δ m (w.or v) xs f last) :
      Through δ h v (x :: xs) f last

variable {δ : Dispatch} {h f : Heap} {v w : Option Value} {xs : List Statement}

theorem normal :
    Runs δ h (loop xs v) f (.ok (.normal w)) ↔ Through δ h v xs f w := by
  induction xs generalizing h v with
  | nil =>
    constructor
    · intro ok
      change Runs δ h (.done (Completion.normal v)) f (.ok (.normal w)) at ok
      cases ok; exact .nil
    · intro ok; cases ok; exact .done
  | cons x xs ih =>
    change run δ _ _ _ _ ↔ _
    rw [cons,run_bind,followed_ok]
    constructor
    · rintro ⟨m,c,item,rest⟩
      cases c with
      | normal u =>
        apply Through.cons item
        apply ih.mp
        cases u <;> cases v <;> exact rest
      | breakLoop u _ | continueLoop u _ =>
        cases u <;> cases v <;> cases rest
      | _ => cases v <;> cases rest
    · intro ok
      cases ok with
      | cons item more =>
        refine ⟨_,_,item,?_⟩
        have rest := ih.mpr more
        rename_i mid u
        cases u <;> cases v <;> exact rest

theorem normal_iff :
    Runs δ h (sequence xs) f (.ok (.normal w)) ↔ Through δ h none xs f w := by
  rw [start,normal]

def fill (v : Option Value) (out : Outcome Completion) : Outcome Completion :=
  out.map (carry v)

def abrupt : Outcome Completion → Prop
  | .ok (.normal _) => False
  | _ => True

private theorem loop_split (x : Statement) {res : Outcome Completion} :
    Runs δ h (loop (x :: xs) v) f res ↔
      (∃ m u, Runs δ h x m (.ok (.normal u)) ∧ Runs δ m (loop xs (u.or v)) f res) ∨
      (∃ out, Runs δ h x f out ∧ abrupt out ∧ res = fill v out) := by
  change run δ _ _ _ _ ↔ _
  rw [cons,run_bind]
  constructor
  · rintro (⟨m,c,item,rest⟩|⟨e,item,rfl⟩)
    · cases c with
      | normal u =>
        left; refine ⟨m,u,item,?_⟩
        cases u <;> cases v <;> exact rest
      | breakLoop u _ | continueLoop u _ =>
        right; cases u <;> cases v <;> cases rest <;> exact ⟨_,item,True.intro,rfl⟩
      | _ =>
        right; cases v <;> cases rest <;> exact ⟨_,item,True.intro,rfl⟩
    · exact .inr ⟨_,item,True.intro,rfl⟩
  · rintro (⟨m,u,item,rest⟩|⟨(_|c),item,stop,rfl⟩)
    · left; refine ⟨m,_,item,?_⟩
      cases u <;> cases v <;> exact rest
    · exact .inr ⟨_,item,rfl⟩
    · left; refine ⟨_,c,item,?_⟩
      cases c with
      | normal => exact False.elim stop
      | breakLoop u _ | continueLoop u _ => cases u <;> cases v <;> exact .done
      | _ => cases v <;> exact .done

def Stopped (δ : Dispatch) (h : Heap) (xs : List Statement) (v : Option Value)
    (f : Heap) (res : Outcome Completion) : Prop :=
  ∃ before x after mid prev out, xs = before ++ x :: after ∧
    Through δ h v before mid prev ∧ Runs δ mid x f out ∧ abrupt out ∧ res = fill prev out

theorem abrupt_iff {res : Outcome Completion} (stop : abrupt res) :
    Runs δ h (loop xs v) f res ↔ Stopped δ h xs v f res := by
  induction xs generalizing h v with
  | nil =>
    constructor
    · intro work
      change Runs δ h (.done (Completion.normal v)) f res at work
      cases work; exact False.elim stop
    · rintro ⟨_ | _,_,_,_,_,_,eq,_⟩ <;> cases eq
  | cons x xs ih =>
    rw [loop_split]
    constructor
    · rintro (⟨m,u,item,rest⟩|⟨out,item,exit,eq⟩)
      · obtain ⟨before,y,after,mid,prev,out,rfl,more,failed⟩ := ih.mp rest
        exact ⟨x :: before,y,after,mid,prev,out,rfl,.cons item more,failed⟩
      · exact ⟨[],x,xs,h,v,out,rfl,.nil,item,exit,eq⟩
    · rintro ⟨(_|⟨y,ys⟩),a,b,m,p,out,eq,through,failed⟩
      · cases eq; cases through; exact .inr ⟨out,failed⟩
      · cases eq
        cases through with
        | cons item more => exact .inl ⟨_,_,item,ih.mpr ⟨ys,_,_,_,_,out,rfl,more,failed⟩⟩

theorem exit_iff {res : Outcome Completion} (stop : abrupt res) :
    Runs δ h (sequence xs) f res ↔ Stopped δ h xs none f res := by
  rw [start,abrupt_iff stop]

/-- A run of a statement list either passes normally through every
statement or stops at the first abrupt completion. -/
theorem sequence_iff {res : Outcome Completion} :
    Runs δ h (sequence xs) f res ↔
      match res with
      | .ok (.normal w) => Through δ h none xs f w
      | _ => Stopped δ h xs none f res := by
  rcases res with err | (_|_|_|_|_)
  · exact exit_iff True.intro
  · exact normal_iff
  all_goals exact exit_iff True.intro

end Ecma262.Runtime.StatementAudit
