module

public import Ecma262.Runtime.ComparisonAudit.Grammar
public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.Runtime.ReferenceRecords.Private

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ComparisonAudit
open ReferenceRecords

variable {δ : Dispatch} {r : Realm}

def expectObject : Value → Effect ObjectId
  | .object o => success o
  | _ => failure .typeError

theorem run_expect (v : Value) : run δ (requireObject v) = expectObject v := by
  cases v <;> first | exact run_done _ | exact run_raise _

/-- No ToObject on the right. Conversion of the left is sequenced after
the type check even though the left expression was evaluated first. -/
def membership (δ : Dispatch) (r : Realm) (x y : Value) : Effect Bool :=
  followed (expectObject y) fun obj =>
    followed (OperatorsAudit.coercion δ (toPropertyKey r.options x)) fun k =>
      method δ obj (.has k)

theorem primitive_target (δ : Dispatch) (r : Realm) (x y : Value)
    (primitive : ∀ o, y ≠ .object o) : membership δ r x y = failure .typeError := by
  cases y <;> first | exact followed_failure _ _ | exact absurd rfl (primitive _)

inductive Resolves (id : JSString) (n : PrivateName) : PrivateEnv → Prop where
  | here {outer before after} (matchesName : n.description = id)
      (first : ∀ a ∈ before, PrivateName.description a ≠ id) :
      Resolves id n (.scope outer (before ++ n :: after))
  | enclosing {outer names} (absent : ∀ a ∈ names, PrivateName.description a ≠ id)
      (found : Resolves id n outer) : Resolves id n (.scope outer names)

theorem resolves_iff {env : PrivateEnv} {id : JSString} {n : PrivateName} :
    env.resolve id = some n ↔ Resolves id n env := by
  constructor
  · induction env with
    | root => simp [PrivateEnv.resolve]
    | scope outer names ih =>
      simp only [PrivateEnv.resolve]
      cases eq : names.find? (·.description == id) with
      | none =>
        simp only [List.find?_eq_none, beq_iff_eq] at eq
        exact fun h => .enclosing eq (ih h)
      | some a =>
        simp only [List.find?_eq_some_iff_append,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at eq
        rintro h
        have same : a = n := Option.some.inj h
        subst a
        obtain ⟨matchesName,before,after,rfl,first⟩ := eq
        exact .here matchesName first
  · intro proof
    induction proof with
    | @here outer before after same first =>
      have found : (before ++ n :: after).find? (·.description == id) = some n := by
        simp only [List.find?_eq_some_iff_append,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne]
        exact ⟨same,before,after,rfl,first⟩
      rw [PrivateEnv.resolve,found]; rfl
    | @enclosing outer names absent _ ih =>
      have missing : names.find? (·.description == id) = none := by
        simpa only [List.find?_eq_none,beq_iff_eq] using absent
      rw [PrivateEnv.resolve,missing]; exact ih

def branded (id : JSString) (obj : ObjectId) : Effect Bool := fun h final out =>
  ∃ ctx env name cell, h.contexts.head? = some ctx ∧ ctx.privateEnv = some env ∧
    Resolves id name env ∧ h.objects obj = some cell ∧ final = h ∧
    ∃ b, out = .ok b ∧ (b = true ↔ ∃ element, (name,element) ∈ cell.privateElements)

theorem brand_iff (c : Cell) (n : PrivateName) :
    (privateElementFind c n).isSome = true ↔ ∃ e, (n,e) ∈ c.privateElements := by
  simp [privateElementFind,List.lookup_isSome_iff,Prod.exists]

private theorem brand_run (obj : ObjectId) (id : JSString) :
    run δ (do
      let env ← required (← currentContext).privateEnv
      let name ← required (env.resolve id)
      return (privateElementFind (← read obj) name).isSome) = branded id obj := by
  funext h final out
  simp only [run,Bind.bind,pure,EnvironmentRecords.context_iff,EnvironmentRecords.required_iff,
    resolves_iff,branded]
  apply propext
  constructor
  · rintro ⟨ctx,top,env,priv,n,resolved,step⟩
    rw [Conventions.question_iff] at step
    rcases step with ⟨_,cell,rd,done⟩|⟨err,rd,_⟩
    · change run δ (Program.done _) _ _ _ at done; rw [run_done] at done
      obtain ⟨c,found,rfl,heq⟩ := EnvironmentRecords.issued rd
      cases heq
      exact ⟨ctx,env,n,cell,top,priv,resolved,found,done.1,_,done.2,brand_iff cell n⟩
    · obtain ⟨_,_,_,bad⟩ := EnvironmentRecords.issued rd
      cases bad
  · rintro ⟨ctx,env,n,cell,top,priv,resolved,found,rfl,b,rfl,correct⟩
    have eq : b = (privateElementFind cell n).isSome := by
      apply Bool.eq_iff_iff.mpr
      exact correct.trans (brand_iff cell n).symm
    subst b
    exact ⟨ctx,top,env,priv,n,resolved,.step (.read found) .done⟩

theorem run_private (id : JSString) (rhs : Evaluation) :
    run δ (privateIn r id rhs) =
      followed (evaluateValue δ r rhs) fun y =>
        followed (expectObject y) (branded id) := by
  unfold privateIn
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_eval]
  congr 1
  funext y
  rw [show @Bind.bind Program _ _ _ = @Program.bind _ _ from rfl,run_bind,run_expect]
  congr 1
  funext obj
  exact brand_run obj id

end Ecma262.Runtime.ComparisonAudit
