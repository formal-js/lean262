module

public import Ecma262.Runtime.TemplateAudit.Registry
public import Ecma262.Runtime.EnvironmentRecords.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TemplateAudit
open Grammar

variable {δ : Dispatch} {r : Realm} {h mid final : Heap}

private def RootCommand (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.newTemplateRoot,out =>
    final = {h with dynamicRootCount := h.dynamicRootCount + 1} ∧
      out = .ok (2*h.dynamicRootCount+1)
  | _,.newScript record,out => ∃ id, h.scripts id = none ∧ final.scripts id = some record ∧ out = .ok id
  | _,_,_ => True

private theorem root_command {cmd : Command α} (exec : Executes δ h cmd final out) :
    RootCommand h final cmd out := by
  cases exec <;> try exact True.intro
  case newTemplateRoot => exact ⟨rfl,rfl⟩
  case newScript fresh => exact ⟨_,fresh,by simp,rfl⟩

theorem dynamic (δ : Dispatch) (h : Heap) :
    Exact δ h freshTemplateRoot {h with dynamicRootCount := h.dynamicRootCount+1}
      (2*h.dynamicRootCount+1) := by
  intro last out
  constructor
  · intro ran
    cases ran with
    | step exec rest => cases rest; exact root_command exec
  · rintro ⟨rfl,rfl⟩; exact .step .newTemplateRoot .done

theorem dynamic_script (ran : Runs δ h freshTemplateRoot final (.ok n)) (r : Realm) (id : Nat) :
    n ≠ (scriptContext r id).templateRoot := by
  obtain ⟨_,eq⟩ := (dynamic δ h _ _).mp ran
  cases eq
  change 2*h.dynamicRootCount+1 ≠ 2*id
  omega

theorem dynamic_distinct (first : Runs δ h freshTemplateRoot mid (.ok n))
    (between : Runs δ mid (p : Program α) next result)
    (second : Runs δ next freshTemplateRoot final (.ok m)) : n < m := by
  obtain ⟨rfl,eq⟩ := (dynamic δ h _ _).mp first
  obtain ⟨_,eq'⟩ := (dynamic δ next _ _).mp second
  cases eq
  cases eq'
  have lower : h.dynamicRootCount+1 ≤ next.dynamicRootCount := (history between).count
  omega

theorem script_root (ran : Runs δ h (.issue (.newScript record)) final (.ok n)) :
    h.scripts n = none ∧ final.scripts n = some record := by
  cases ran with
  | step exec rest =>
    cases rest
    obtain ⟨_,free,now,eq⟩ := root_command exec
    cases eq
    exact ⟨free,now⟩

theorem script_distinct (first : Runs δ h (.issue (.newScript record)) mid (.ok n))
    (between : Runs δ mid (p : Program α) next result)
    (second : Runs δ next (.issue (.newScript other)) final (.ok m)) (r s : Realm) :
    (scriptContext r n).templateRoot ≠ (scriptContext s m).templateRoot := by
  have live : next.scripts n = some record := (history between).scripts (script_root first).2
  have free := (script_root second).1
  have diff : n ≠ m := by rintro rfl; rw [live] at free; contradiction
  change 2*n ≠ 2*m
  omega

/-- Child indices are prepended. Diverging sibling indices at any
depth cannot be erased by descending to further child nodes. -/
theorem paths (above left right : List Nat) (ne : i ≠ j) :
    left ++ i :: above ≠ right ++ j :: above := by
  intro eq
  rw [← List.singleton_append,← List.singleton_append (x := j),← List.append_assoc,
    ← List.append_assoc] at eq
  have same := List.append_cancel_right eq
  have rev := congrArg List.reverse same
  simp at rev
  exact ne rev.1

/-- The function creation algorithm copies the root from the defining
execution context, irrespective of the newly allocated function object. -/
theorem capture {initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy}
    (ran : Runs (ecmaDispatch initial opts host policy) h
      (ordinaryFunctionCreate proto source params code strict lexicalThis env priv async
        (some path) flags) final (.ok fn)) :
    ∃ ctx c slots, h.contexts.head? = some ctx ∧ h.objects fn = none ∧
      final.objects fn = some c ∧ c.realm = some ctx.realm ∧ c.flavor = .function slots ∧
      slots.site = ⟨ctx.templateRoot,path⟩ := by
  unfold ordinaryFunctionCreate at ran
  obtain ⟨ctx,top,rest⟩ := EnvironmentRecords.context_iff.mp ran
  dsimp only [pure,Bind.bind,Program.done,Program.bind] at rest
  cases rest with
  | step exec more =>
    obtain ⟨rfl,rfl⟩ := EnvironmentRecords.evidence exec
    dsimp only [Program.bind] at more
    obtain ⟨_,_,alloc,tail⟩ := Conventions.steps_iff.mp more
    obtain ⟨obj,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp alloc
    obtain ⟨_,_,length,ret⟩ := Conventions.steps_iff.mp tail
    unfold setFunctionLength definePropertyOrThrow checkSuccess at length
    obtain ⟨_,_,changed,check⟩ := Conventions.steps_iff.mp length
    obtain ⟨cell,body,live,dispatch,update⟩ := Conventions.method_iff.mp changed
    rw [Heap.get_set] at live
    cases live
    simp only [ecmaDispatch,functionBody,ordinaryBody,Option.some.injEq] at dispatch
    cases dispatch
    obtain ⟨rfl,rfl⟩ := (ArrayInstances.save_iff (Heap.get_set ..) _).mp update
    cases check
    cases ret
    exact ⟨ctx,_,_,top,free,Heap.get_set ..,rfl,rfl,rfl⟩

/-- Calling a closure reinstates its defining root, even when the
caller belongs to a different script or realm. -/
theorem restore (ran : Runs δ h (prepareForOrdinaryCall r fn slots target) final (.ok ctx)) :
    ctx.realm = r ∧ ctx.templateRoot = slots.site.root := by
  unfold prepareForOrdinaryCall at ran
  obtain ⟨_,_,created,ret⟩ := Conventions.steps_iff.mp ran
  obtain ⟨_,_,_,rfl⟩ := EnvironmentRecords.fresh_iff.mp created
  cases ret
  exact ⟨rfl,rfl⟩

end Ecma262.Runtime.TemplateAudit
