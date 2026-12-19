module

public import Ecma262.Runtime.StatementAudit.SiteInfo

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar ASI SourceAgreement.Localization

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

inductive Form (c : Config) (ev : Node → Prop) : Node → Prop where
  | empty : Form c ev (.production .Block ts ρ [.terminal a,.terminal b])
  | body (items : Items c ev x) : Form c ev (.production .Block ts ρ [.terminal a,x,.terminal b])

variable {c : Config} {ts us rest : Grammar.Stream} {ρ σ : Env}
  {xs : List Node} {n x y : Node} {s : Site} {r : Realm}

theorem Form.raw (p : Licensed c .Block ρ ts rest xs) (off : ρ .Return = false) :
    Form c (Raw c) (.production .Block ts ρ xs) := by
  obtain ⟨r,m,_,_,d,forest⟩ := p
  change r ∈ rulesBlock at m
  cases List.mem_singleton.mp m
  generalize ts ++ rest = input at d forest
  cases d with
  | word _ more =>
    cases more with
    | skip last =>
      cases last with
      | word _ end' => cases end'; rw [←forest]; exact .empty
    | take sub =>
      cases sub with
      | call rule guard inside check last =>
        cases last with
        | word _ end' =>
          cases end'
          rw [←forest]
          exact .body (items ⟨_,rule,guard,check,inside,rfl⟩ off)

private theorem children (step : Refines c (.production nt ts ρ xs) y)
    (k : nt = .BlockStatement ∨ nt = .Block) :
    ∃ ys, y = .production nt ts ρ ys ∧ RefinesChildren c xs ys := by
  rcases k with rfl|rfl <;> cases step with
  | unchanged =>
    refine ⟨_,rfl,?_⟩
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons .unchanged ih
  | production sub => exact ⟨_,rfl,sub⟩
  | assignment _ _ context => simp [Supplemental.assignmentContext] at context

theorem Form.restored (p : Form c (Raw c) x) (step : Refines c x y) (marks : List Bool) :
    Form c (Origin c) (restoreSpans marks y) := by
  cases p with
  | empty =>
    obtain ⟨_,rfl,h⟩ := children step (.inr rfl)
    cases h with
    | cons first more =>
      cases first
      cases more with
      | cons end' lastNil => cases end'; cases lastNil; exact .empty
  | @body list ts ρ a b raw =>
    obtain ⟨_,rfl,h⟩ := children step (.inr rfl)
    cases h with
    | cons first more =>
      cases first
      cases more with
      | cons middle last =>
        cases last with
        | cons end' lastNil =>
          cases end'; cases lastNil
          exact .body (raw.restored middle (marks.drop a.length))

theorem of_origin (origin : Origin (base r) s.tree) (tag : s.tree.symbol = some .BlockStatement) :
    ∃ ts ρ b, s.tree = .production .BlockStatement ts ρ [b] ∧
      Form (base r) (Origin (base r)) b := by
  obtain ⟨_,_,marks,raw,step,eq⟩ := origin
  rw [eq] at tag
  cases raw with
  | @licensed nt _ u suffix _ lic _ off =>
    have tag : nt = .BlockStatement := by cases step <;> exact Option.some.inj tag
    subst nt
    obtain ⟨r,m,_,_,d,forest⟩ := lic
    change r ∈ rulesBlockStatement at m
    cases List.mem_singleton.mp m
    generalize u ++ suffix = input at d forest
    cases d with
    | call member guard inside check done =>
      cases done
      rw [←forest] at step
      obtain ⟨_,rfl,t⟩ := children step (.inl rfl)
      cases t with
      | cons child last =>
        cases last
        rw [eq]
        exact ⟨_,_,_,rfl,(Form.raw ⟨_,member,guard,check,inside,rfl⟩ off).restored child marks⟩

theorem shape (req : Request r n y s .BlockStatement) :
    ∃ ts ρ b, s.tree = .production .BlockStatement ts ρ [b] ∧
      Form (base r) (Origin (base r)) b := of_origin req.original req.tag

end Ecma262.Runtime.StatementAudit.Blocks
