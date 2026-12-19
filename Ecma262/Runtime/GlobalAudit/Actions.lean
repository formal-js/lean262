module

public import Ecma262.Runtime.GlobalAudit.Web
public import Ecma262.Runtime.LoopAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit
open ReferenceRecords

/-- The order of the capability checks is observable even if no new
binding is ultimately installed. Retain the duplicates in that phase. -/
def actions (env : EnvId) (ls : List LexicalName) (ds : List VarScoped) (sites : Sites) :=
  let fs := winners ds
  let vs := requiredVars (names fs) ds
  let declared := names fs.reverse ++ vs.eraseDups
  ls.map (checkLexical env) ++
  (ds.flatMap VarScoped.names).map (checkExisting env) ++
  fs.reverse.map (checkFunction env) ++
  vs.map (checkVariable env) ++
  [annex env declared sites] ++
  ls.map (newLexical env) ++
  fs.map (allocate env) ++
  vs.eraseDups.map (newVariable env)

theorem map_visit (act : α → Program Unit) (xs : List α) :
    visit id (xs.map act) = visit act xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,visit,ih,id]

theorem exact_program (env ls ds sites) :
    globalDeclarationInstantiation env ls ds sites = visit id (actions env ls ds sites) := by
  rw [stages_eq]
  simp only [stages,actions,visit_append,map_visit,visit,id,Bind.bind,pure,Program.bind_assoc,
    done_bind,annex_eq]
  rw [right_unit]

/-- All prior steps returned normally. There is no requirement on
operations after the first failure, even if they would have no result. -/
inductive Prefix (δ : Dispatch) : Heap → List (Program Unit) → Heap → Prop where
  | nil : Prefix δ h [] h
  | cons (one : Runs δ h x mid (.ok ())) (more : Prefix δ mid xs f) :
      Prefix δ h (x :: xs) f

variable {δ : Dispatch} {h f : Heap} {xs : List (Program Unit)} {err : Abrupt}

theorem success_iff :
    Runs δ h (visit id xs) f (.ok ()) ↔ Prefix δ h xs f := by
  induction xs generalizing h with
  | nil => exact ⟨fun ok => by cases ok; exact .nil,fun ok => by cases ok; exact .done⟩
  | cons x xs ih =>
    change run δ _ _ _ _ ↔ _
    rw [visit,run_bind,followed_ok]
    constructor
    · rintro ⟨mid,_,first,last⟩
      exact .cons first (ih.mp last)
    · intro ok
      cases ok with
      | cons first last => exact ⟨_,_,first,ih.mpr last⟩

theorem failure_iff :
    Runs δ h (visit id xs) f (.error err) ↔
      ∃ left op right mid, xs = left ++ op :: right ∧ Prefix δ h left mid ∧
        Runs δ mid op f (.error err) := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,_,_,eq,_⟩; simp at eq
  | cons x xs ih =>
    change run δ _ _ _ _ ↔ _
    rw [visit,run_bind,followed_error]
    constructor
    · rintro (bad|⟨mid,_,one,bad⟩)
      · exact ⟨[],_,_,_,rfl,.nil,bad⟩
      · obtain ⟨left,op,right,m,rfl,rest,stop⟩ := ih.mp bad
        exact ⟨x::left,op,right,m,rfl,.cons one rest,stop⟩
    · rintro ⟨(_|⟨y,ys⟩),op,right,m,eq,pre,stop⟩
      · cases eq; cases pre; exact .inl stop
      · cases eq
        cases pre with
        | cons one more => exact .inr ⟨_,_,one,ih.mpr ⟨_,_,_,_,rfl,more,stop⟩⟩

end Ecma262.Runtime.GlobalAudit
