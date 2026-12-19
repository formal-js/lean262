module

public import Ecma262.Runtime.EnvironmentRecords.Effects
public import Ecma262.Runtime.Conventions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- Recursive GetIdentifierReference. A with-object may run arbitrary
getters and proxy traps. The recursive premise starts in the resulting
heap and uses the environment's outer reference. -/
inductive Lookup (δ : Dispatch) (r : Realm) (name : JSString) (strict : Bool) :
    Heap → Option EnvId → Heap → Outcome Reference → Prop
  | exhausted : Lookup δ r name strict h none h (.ok ⟨.unresolved name,strict⟩)
  | found {id : EnvId} (env : h.envs id = some e) (yes : Runs δ h (hasBinding r e name) final (.ok true)) :
      Lookup δ r name strict h (some id) final (.ok ⟨.binding id name,strict⟩)
  | outer {id : EnvId} (env : h.envs id = some e) (no : Runs δ h (hasBinding r e name) mid (.ok false))
      (next : Lookup δ r name strict mid e.outer final out) :
      Lookup δ r name strict h (some id) final out
  | abrupt {id : EnvId} (env : h.envs id = some e) (bad : Runs δ h (hasBinding r e name) final (.error err)) :
      Lookup δ r name strict h (some id) final (.error err)

variable {δ : Dispatch} {r : Realm} {name : JSString} {strict : Bool}
    {h after : Heap} {start : Option EnvId} {out : Outcome Reference}

private def probe (r : Realm) (name : JSString) (strict : Bool) (current : Option EnvId) :
    Program (Option EnvId ⊕ Reference) := do
  let some id := current | return .inr ⟨.unresolved name,strict⟩
  let e ← readEnv id
  if ← hasBinding r e name then return .inr ⟨.binding id name,strict⟩
  return .inl e.outer

private theorem found_or_empty {ref : Reference}
    (run : Runs δ h (probe r name strict start) after (.ok (.inr ref))) :
    Lookup δ r name strict h start after (.ok ref) := by
  cases start with
  | none => cases run; exact .exhausted
  | some id =>
    simp only [probe,bind] at run
    obtain ⟨e,entry,query⟩ := read_iff.mp run
    rcases Conventions.question_iff.mp query with ⟨mid,b,check,tail⟩|⟨_,_,bad⟩
    · cases b <;> cases tail
      exact .found entry check
    · contradiction

private theorem failed {err : Abrupt}
    (run : Runs δ h (probe r name strict start) after (.error err)) :
    Lookup δ r name strict h start after (.error err) := by
  cases start with
  | none => cases run
  | some id =>
    simp only [probe,bind] at run
    obtain ⟨e,entry,query⟩ := read_iff.mp run
    rcases Conventions.question_iff.mp query with ⟨mid,b,check,tail⟩|⟨err,check,eq⟩
    · cases b <;> cases tail
    · cases eq; exact .abrupt entry check

private theorem next {mid : Heap} {following : Option EnvId}
    (run : Runs δ h (probe r name strict start) mid (.ok (.inl following)))
    (ih : Lookup δ r name strict mid following after out) :
    Lookup δ r name strict h start after out := by
  cases start with
  | none => cases run
  | some id =>
    simp only [probe,bind] at run
    obtain ⟨e,entry,query⟩ := read_iff.mp run
    rcases Conventions.question_iff.mp query with ⟨mid,b,check,tail⟩|⟨_,_,bad⟩
    · cases b <;> cases tail
      exact .outer entry check ih
    · contradiction

/-- Equivalence with the executable loop, including unsuccessful searches,
arbitrarily many outer environments and all abrupt completions. -/
theorem identifier_iff :
    Runs δ h (getIdentifierReference r start name strict) after out ↔
      Lookup δ r name strict h start after out := by
  change Runs δ h (Program.repeatFrom start (probe r name strict)) after out ↔ _
  rw [Conventions.repeat_iff]
  constructor
  · exact iterate (Lookup δ r name strict) found_or_empty failed next
  · intro proof
    induction proof with
    | exhausted => exact .stop .done
    | found entry check => exact .stop (.step (.readEnv entry) (check.bind_normal .done))
    | abrupt entry check => exact .abrupt (.step (.readEnv entry) check.bind_abrupt)
    | outer entry check _ ih => exact .more (.step (.readEnv entry) (check.bind_normal .done)) ih

theorem resolve_iff :
    Runs δ h (resolveBinding name strict start) after out ↔
      ∃ ctx id, h.contexts.head? = some ctx ∧ (start <|> ctx.lexical) = some id ∧
        Lookup δ ctx.realm name strict h (some id) after out := by
  simp only [resolveBinding,bind,context_iff,required_iff,identifier_iff]
  constructor
  · rintro ⟨ctx,head,id,env,result⟩
    exact ⟨ctx,id,head,env,result⟩
  · rintro ⟨ctx,id,head,env,result⟩
    exact ⟨ctx,head,id,env,result⟩

theorem Lookup.reference (proof : Lookup δ r name strict h start after (.ok ref)) :
    ref = ⟨.unresolved name,strict⟩ ∨ ∃ id, ref = ⟨.binding id name,strict⟩ := by
  generalize eq : Except.ok ref = answer at proof
  induction proof with
  | exhausted => cases eq; exact .inl rfl
  | found => cases eq; exact .inr ⟨_,rfl⟩
  | outer _ _ _ ih => exact ih eq
  | abrupt => contradiction

end Ecma262.Runtime.EnvironmentRecords
