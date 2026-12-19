module

public import Ecma262.Runtime.HostLayer.Fields.Records
public import Ecma262.Runtime.JSONAgreement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.JSONModuleAudit
open Grammar JSON HostLayer.Fields

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {m : ModuleId} {r : Realm} {s : JSString}
  {v : Value} {node : Node} {tree : Tree}

/-- The closure is represented by its captured ECMAScript value.
jsonSource is separate provenance used for HostLoadImportedModule. -/
def record (r : Realm) (v : Value) (source : Option JSString := none)
    (env : Option EnvId := none) : ModuleRecord :=
  {realm := r, code := .defaultExport v, jsonSource := source, environment := env}

theorem create :
    Runs δ h (createDefaultExportSyntheticModule r v) f out ↔
    ∃ id, h.modules id = none ∧ f = h.setModule id (record r v) ∧ out = .ok id := by
  constructor
  · exact fun run => store run
  · rintro ⟨id,fresh,rfl,rfl⟩
    exact (synthetic v).mpr ⟨fresh,rfl⟩

def save (r : Realm) (s : JSString) (v : Value) : Program ModuleId := do
  let id ← createDefaultExportSyntheticModule r v
  writeModule id {← readModule id with jsonSource := some s}
  return id

theorem get_set (h : Heap) (m : ModuleId) (x : ModuleRecord) :
    (h.setModule m x).modules m = some x := by simp [Heap.setModule]

theorem overwrite (h : Heap) (m : ModuleId) (x y : ModuleRecord) :
    (h.setModule m x).setModule m y = h.setModule m y := by
  unfold Heap.setModule
  congr 1
  funext i
  split <;> simp_all

/-- The extra provenance update does not perform a second allocation or
admit any abrupt completion. The equation determines the entire heap. -/
theorem save_iff :
    Runs δ h (save r s v) f out ↔
    ∃ id, h.modules id = none ∧ f = h.setModule id (record r v (some s)) ∧ out = .ok id := by
  constructor
  · intro done
    cases done with | step made loaded =>
    obtain ⟨id,fresh,rfl,rfl⟩ := storage made
    cases loaded with | step read written =>
    obtain ⟨x,live,rfl,rfl⟩ := storage read
    rw [get_set] at live
    cases live
    cases written with | step write last =>
    obtain ⟨_,rfl,rfl⟩ := storage write
    cases last
    exact ⟨id,fresh,overwrite ..,rfl⟩
  · rintro ⟨id,fresh,rfl,rfl⟩
    rw [←overwrite h id (record r v)]
    have seen := get_set h id (record r v)
    exact .step (.newModule fresh) (.step (.readModule seen) (.step (.writeModule seen) .done))

theorem parsed (d : Script.Derived r s node tree) :
    parseJSONModule r s = Program.bind (Script.evaluate r node) (fun result => save r s result.value) :=
  d.continueWith (fun result => save r s result.value)

private theorem value_node (d : Script.Derived r s node tree)
    (exec : Runs δ h (Script.evaluate r node) f (.ok result)) :
    result.parseNode = node := by
  rw [Script.evaluated d.projects] at exec
  obtain ⟨_,_,_,last⟩ := SourceSuccess.bind_ok exec
  cases last
  rfl

theorem invalid (bad : ¬JSONText.Text (UTF16.stringToCodePoints s)) :
    parseJSONModule r s = .raise .syntaxError := by
  have none : Parser.document r.options.roundUp s = none := by
    cases doc : Parser.document r.options.roundUp s with
    | none => rfl
    | some t => exact (bad ((JSONText.exact _ _).mp ⟨t,doc⟩)).elim
  unfold parseJSONModule parseJSON
  rw [none]
  rfl

/-- No determinism or totality hypothesis on object allocation. When
evaluation succeeds, all literal effects happen before choosing the
fresh module identity. -/
theorem normal_iff :
    Runs δ h (parseJSONModule r s) f (.ok m) ↔
    ∃ node tree before value, Script.Derived r s node tree ∧
      Runs δ h (Script.evaluate r node) before (.ok ⟨node,value⟩) ∧
      before.modules m = none ∧ f = before.setModule m (record r value (some s)) := by
  constructor
  · intro run
    by_cases text : JSONText.Text (UTF16.stringToCodePoints s)
    · obtain ⟨_,n,t,_,_,d,_⟩ := Script.derive r s text
      rw [parsed d] at run
      obtain ⟨before,⟨other,v⟩,read,created⟩ := SourceSuccess.bind_ok run
      have eq : other = n := value_node d read
      subst other
      obtain ⟨_,free,final,eq⟩ := save_iff.mp created
      cases eq
      exact ⟨_,_,_,_,d,read,free,final⟩
    · rw [invalid text] at run;cases run
  · rintro ⟨_,_,_,_,d,read,free,final⟩
    rw [parsed d]
    exact Runs.bind_normal read (save_iff.mpr ⟨_,free,final,rfl⟩)

/-- Parsing failure is a syntax fault before any heap effects. An
exception from evaluation is propagated with precisely its post-state.
In neither case is there a subsequent synthetic module creation. -/
theorem abrupt_iff :
    Runs δ h (parseJSONModule r s) f (.error e) ↔
    (¬JSONText.Text (UTF16.stringToCodePoints s) ∧ f = h ∧ e = .fault .syntaxError) ∨
      ∃ node tree, Script.Derived r s node tree ∧ Runs δ h (Script.evaluate r node) f (.error e) := by
  constructor
  · intro run
    by_cases text : JSONText.Text (UTF16.stringToCodePoints s)
    · obtain ⟨_,n,t,_,_,d,_⟩ := Script.derive r s text
      rw [parsed d,Conventions.steps_iff] at run
      obtain ⟨mid,result,eval,last⟩ := run
      cases result with
      | error err => cases last;exact .inr ⟨_,_,d,eval⟩
      | ok recd =>
        obtain ⟨_,_,_,eq⟩ := save_iff.mp last
        contradiction
    · rw [invalid text] at run
      cases run
      exact .inl ⟨text,rfl,rfl⟩
  · rintro (⟨bad,rfl,rfl⟩|⟨_,_,d,err⟩)
    · rw [invalid bad];exact .done
    · rw [parsed d];exact Runs.bind_abrupt err

theorem invalid_throw (bad : ¬JSONText.Text (UTF16.stringToCodePoints s)) (fresh : h.objects obj = none) :
    Runs δ h (exposeThrow r (parseJSONModule r s))
      (h.set obj (errorCell (r.errorProto (.native .syntaxError)))) (.error (.thrown (.object obj))) :=
  Runs.expose_fault _ (abrupt_iff.mpr (.inl ⟨bad,rfl,rfl⟩)) fresh

end Ecma262.Runtime.JSONModuleAudit
