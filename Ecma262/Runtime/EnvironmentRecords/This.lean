module

public import Ecma262.Runtime.EnvironmentRecords.Resolution

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.EnvironmentRecords

/-- The first record with a this binding. In particular lexical functions
are crossed and a module stops the search, even though its value is
undefined. The outer reference cannot be null at a skipped record. -/
inductive Receiver (h : Heap) : EnvId → EnvId → Environment → Prop
  | here (found : h.envs i = some e) (yes : e.hasThis = true) : Receiver h i i e
  | skip (found : h.envs i = some e) (no : e.hasThis = false)
      (outer : e.outer = some j) (next : Receiver h j k result) : Receiver h i k result

variable {h after : Heap} {δ : Dispatch} {i j : EnvId} {e : Environment}

theorem Receiver.target (path : Receiver h i j e) :
    h.envs j = some e ∧ e.hasThis = true := by
  induction path with
  | here found yes => exact ⟨found,yes⟩
  | skip _ _ _ _ ih => exact ih

theorem Receiver.unique (path : Receiver h i j e) (other : Receiver h i k f) :
    j = k ∧ e = f := by
  induction path with
  | here => cases other <;> grind
  | skip _ _ _ _ ih =>
    cases other <;> grind

private def seek (id : EnvId) : Program (EnvId ⊕ EnvId × Environment) := do
  let e ← readEnv id
  if e.hasThis then return .inr (id,e)
  return .inl (← required e.outer)

private def located (h : Heap) (i : EnvId) (after : Heap)
    (out : Outcome (EnvId × Environment)) :=
  ∃ j e, after = h ∧ out = .ok (j,e) ∧ Receiver h i j e

private theorem seek_iff : Repeats δ h i seek after out ↔ located h i after out := by
  constructor
  · intro steps
    refine iterate located ?_ ?_ ?_ steps
    · intro x y a v run
      simp only [seek,bind,read_iff] at run
      obtain ⟨e,found,rest⟩ := run
      split at rest
      · rename_i yes
        cases rest
        exact ⟨_,_,rfl,rfl,.here found yes⟩
      · obtain ⟨_,_,tail⟩ := required_iff.mp rest
        cases tail
    · intro x y a err run
      simp only [seek,bind,read_iff] at run
      obtain ⟨e,found,rest⟩ := run
      split at rest
      · cases rest
      · obtain ⟨_,_,tail⟩ := required_iff.mp rest
        cases tail
    · intro x y z a b result run ih
      simp only [seek,bind,read_iff] at run
      obtain ⟨e,found,rest⟩ := run
      split at rest
      · cases rest
      · rename_i no
        obtain ⟨_,outer,tail⟩ := required_iff.mp rest
        cases tail
        obtain ⟨j,e',rfl,rfl,path⟩ := ih
        exact ⟨_,_,rfl,rfl,.skip found (by simpa using no) outer path⟩
  · rintro ⟨j,e,rfl,rfl,path⟩
    induction path with
    | here found yes =>
      apply Repeats.stop
      simp only [seek,bind,read_at found,yes,ite_true]
      exact .done
    | skip found no outer _ ih =>
      refine .more ?_ ih
      simp only [seek,bind,read_at found,no,Bool.false_eq_true,ite_false,required_iff]
      exact ⟨_,outer,.done⟩

def CurrentThis (h : Heap) (j : EnvId) (e : Environment) :=
  ∃ ctx i, h.contexts.head? = some ctx ∧ ctx.lexical = some i ∧ Receiver h i j e

theorem this_iff :
    Runs δ h getThisEnvironment after out ↔
      ∃ j e, after = h ∧ out = .ok (j,e) ∧ CurrentThis h j e := by
  change Runs δ h (Program.bind currentContext fun ctx =>
    Program.bind (required ctx.lexical) fun start => Program.repeatFrom start seek) after out ↔ _
  simp only [context_iff,required_iff,Conventions.repeat_iff,seek_iff,located,CurrentThis]
  constructor
  · rintro ⟨ctx,head,i,lex,j,e,rfl,rfl,path⟩
    exact ⟨j,e,rfl,rfl,ctx,i,head,lex,path⟩
  · rintro ⟨j,e,rfl,rfl,ctx,i,head,lex,path⟩
    exact ⟨ctx,head,i,lex,j,e,rfl,rfl,path⟩

theorem this_bind_iff {k : EnvId × Environment → Program α} {out : Outcome α} :
    Runs δ h (Program.bind getThisEnvironment k) after out ↔
      ∃ j e, CurrentThis h j e ∧ Runs δ h (k (j,e)) after out := by
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨mid,pair,first,last⟩|⟨err,bad,_⟩)
    · obtain ⟨j,e,rfl,eq,whereThis⟩ := this_iff.mp first
      cases eq
      exact ⟨_,_,whereThis,last⟩
    · obtain ⟨_,_,_,eq,_⟩ := this_iff.mp bad
      contradiction
  · rintro ⟨j,e,whereThis,last⟩
    exact .inl ⟨_,_,this_iff.mpr ⟨j,e,rfl,rfl,whereThis⟩,last⟩

theorem resolve_this_iff :
    Runs δ h resolveThisBinding after out ↔
      ∃ j e, CurrentThis h j e ∧ Runs δ h (getThisBinding e) after out :=
  this_bind_iff (k := fun pair => getThisBinding pair.2)

theorem new_target_iff :
    Runs δ h getNewTarget after out ↔
      ∃ j f, CurrentThis h j (.function f) ∧ after = h ∧
        out = .ok ((f.newTarget.map Value.object).getD .undefined) := by
  simp only [getNewTarget,bind,this_bind_iff]
  constructor
  · rintro ⟨j,e,ctx,run⟩
    cases e <;> first | exact False.elim (no_required run) | skip
    cases run
    exact ⟨_,_,ctx,rfl,rfl⟩
  · rintro ⟨j,f,ctx,rfl,rfl⟩
    exact ⟨_,_,ctx,.done⟩

/-- The successful BindThisValue result is unused. Its observable
contribution is the single write of the initialized this binding. -/
theorem bind_this_iff {f : FunctionEnv} (found : h.envs i = some (.function f)) :
    Runs δ h (bindThisValue i v) after out ↔
    (f.thisBinding = .uninitialized ∧
      after = store h i (.function {f with thisBinding := .initialized v}) ∧ out = .ok ()) ∨
    ((∃ prior, f.thisBinding = .initialized prior) ∧ after = h ∧ out = .error (.fault .referenceError)) := by
  simp only [bindThisValue,bind,read_at found]
  cases f with
  | mk d o status target =>
    cases status with
    | lexical => simp; exact no_required
    | uninitialized =>
      simp only [reduceCtorEq,true_and,false_and,or_false,exists_false]
      exact write_iff found
    | initialized prior =>
      simp only [reduceCtorEq,false_and,false_or,ThisBinding.initialized.injEq,exists_eq',true_and]
      exact finish_iff

end Ecma262.Runtime.EnvironmentRecords
