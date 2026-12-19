module

public import Ecma262.Runtime.ArrayMoves.Series
public import Ecma262.Runtime.ArrayPublic.Receiver

@[expose] public section

namespace Ecma262.Runtime.ArrayEnds
open ReferenceRecords ArrayMoves
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A fixed order of calls to internal methods. The property reads
themselves are live, including inherited properties and proxy traps. -/
def actions : List (Effect Unit) → Effect α → Effect α
  | [],k => k
  | p::ps,k => followed p (fun _ => actions ps k)

variable {δ : Dispatch} {h z : Heap} {ps qs : List (Effect Unit)} {last : Effect α}
    {step : β → Effect Unit} {body : β → PUnit → Program (ForInStep PUnit)}

theorem run_actions (xs : List β) (tail : Program α)
    (one : ∀ x, run δ (body x .unit) = yielding (step x)) :
    run δ (Program.bind (forIn xs PUnit.unit body) fun _ => tail) =
      actions (xs.map step) (run δ tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,Bind.bind,Program.bind_assoc,List.map_cons,actions]
    rw [run_bind,one,yielding,followed_assoc]
    simp only [followed_success]
    exact congrArg (followed (step x)) (funext fun _ => ih)

theorem append : actions (ps ++ qs) last = actions ps (actions qs last) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,actions,ih]

inductive Performed : List (Effect Unit) → Heap → Heap → Prop
  | nil {h : Heap} : Performed [] h h
  | cons {h m z : Heap} {p : Effect Unit} {ps : List (Effect Unit)} (first : p h m (.ok ())) (more : Performed ps m z) : Performed (p::ps) h z

theorem ok :
    actions ps last h z (.ok v) ↔
      ∃ m, Performed ps h m ∧ last m z (.ok v) := by
  induction ps generalizing h with
  | nil =>
    exact ⟨fun x => ⟨_,.nil,x⟩,by rintro ⟨_,p,x⟩; cases p; exact x⟩
  | cons p ps ih =>
    rw [actions,followed_ok]
    constructor
    · rintro ⟨_,_,first,more⟩
      obtain ⟨_,done,result⟩ := ih.mp more
      exact ⟨_,.cons first done,result⟩
    · rintro ⟨_,done,result⟩
      cases done with
      | cons first rest => exact ⟨_,(),first,ih.mpr ⟨_,rest,result⟩⟩

/-- Either the final operation failed or one particular scheduled
operation failed. In the second case no suffix is run. -/
theorem error :
    actions ps last h z (.error e) ↔
      (∃ before op after m, ps = before ++ op::after ∧ Performed before h m ∧
        op m z (.error e)) ∨
      (∃ m, Performed ps h m ∧ last m z (.error e)) := by
  induction ps generalizing h with
  | nil =>
    constructor
    · exact fun x => .inr ⟨_,.nil,x⟩
    · rintro (⟨_,_,_,_,eq,_⟩|⟨_,p,x⟩)
      · simp at eq
      · cases p; exact x
  | cons p ps ih =>
    rw [actions,followed_error]
    constructor
    · rintro (bad|⟨_,_,first,rest⟩)
      · exact .inl ⟨[],p,ps,h,rfl,.nil,bad⟩
      rcases ih.mp rest with ⟨xs,q,ys,m,rfl,done,bad⟩|⟨_,done,bad⟩
      · exact .inl ⟨p::xs,q,ys,m,rfl,.cons first done,bad⟩
      · exact .inr ⟨_,.cons first done,bad⟩
    · rintro (⟨xs,q,ys,m,eq,done,bad⟩|⟨_,done,bad⟩)
      · cases done with
        | nil => cases eq; exact .inl bad
        | cons first rest =>
          cases eq
          exact .inr ⟨_,(),first,ih.mpr (.inl ⟨_,_,_,_,rfl,rest,bad⟩)⟩
      · cases done with
        | cons first rest => exact .inr ⟨_,(),first,ih.mpr (.inr ⟨_,rest,bad⟩)⟩

end Ecma262.Runtime.ArrayEnds
