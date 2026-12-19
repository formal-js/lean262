module

public import Ecma262.Runtime.SourceDecision.Blocks.Storage
public import Ecma262.Runtime.BlockExecution
public import Ecma262.Runtime.Runner.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI SourceCode Conformance SourceSuccess
open SourceRejection SourceAgreement.Blocks BlockExecution
open BlockText (Balanced Mark)

variable {id : Nat} {p : Profile} {src : Source} {h final : Heap} {host : Option Nat}

private def preservedEnv (h final : Heap) : {α : Type} → Command α → Prop
  | _, .newScript _ => final.envs = h.envs
  | _, _ => True

private theorem env_step {cmd : Command α} (step : Executes δ h cmd final out) :
    preservedEnv h final cmd := by
  cases step <;> first | exact True.intro | rfl

theorem environments (run : Runs δ h (parseScript r text host opts) final (.ok (.ok id))) :
    final.envs = h.envs := by
  unfold parseScript at run
  obtain ⟨_,_,read,store⟩ := bind_ok (reported run)
  obtain ⟨rfl,_⟩ := script_code read
  cases store with
  | step cmd tail => cases tail; exact env_step cmd

theorem record (held : h.scripts id = some ⟨p.realm,tree,host⟩)
    (compiled : scripts p tree = .ok body) (code : EmptyCode p.realm body) (fresh : Supply h) :
    ∃ final, Runs p.dispatch h (evaluateScriptRecord id p.opts) final
      (.ok (.normal (some .undefined))) ∧ Preserved h final := by
  obtain ⟨a,b,c,d⟩ := code
  obtain ⟨final,run,kept⟩ := BlockExecution.script (body := body.denote p.realm) p.dispatch id a b
    (by simp only [ScriptBody.denote,c,List.map_nil]) d fresh
  refine ⟨final,?_,kept⟩
  unfold evaluateScriptRecord
  apply Runs.bind_normal (show Runs p.dispatch h (Program.issue (.readScript id)) h
    (.ok ⟨p.realm,tree,host⟩) from .step (.readScript held) .done)
  unfold scripts at compiled
  simp only [compiled]
  exact run

/-- A complete Script run for every balanced source on this alphabet.
The only extra allocations after ParseScript are fresh environments
whose outer links reflect the dynamic nesting of non-empty blocks. -/
theorem execute (p : Profile) (valid : Balanced src) (slot : h.scripts id = none)
    (fresh : Supply h) (host : Option Nat) :
    ∃ final, Runs p.dispatch h (Runner.script p.realm (.points src) host p.opts)
      final (.ok (.ok (.normal (some .undefined)))) ∧
      ∃ mid, Runs p.dispatch h (parseScript p.realm (.points src) host p.opts)
        mid (.ok (.ok id)) ∧ Preserved mid final := by
  obtain ⟨tree,body,mid,_,_,parse,held,compiled,code⟩ := storeScript (host := host) p valid slot
  have enough : Supply mid := by
    unfold Supply
    rw [environments parse]
    exact fresh
  obtain ⟨final,run,kept⟩ := record held compiled code enough
  refine ⟨final,?_,mid,parse,kept⟩
  unfold Runner.script
  apply Runs.bind_normal parse
  exact Runs.bind_normal run .done

theorem successful (only : ∀ x ∈ src, Mark x)
    (run : Runs δ h (Runner.script r (.points src) host opts) final (.ok (.ok c))) :
    Balanced src := by
  unfold Runner.script at run
  obtain ⟨_,result,parse,tail⟩ := bind_ok run
  cases result with
  | error => cases tail
  | ok _ =>
    obtain ⟨_,ok,_⟩ := SourceSuccess.script parse
    exact balanced (entry := .script) (f := sourceFeatures r opts) only ok.parsed

theorem execution_iff (p : Profile) (only : ∀ x ∈ src, Mark x) (slot : h.scripts id = none)
    (fresh : Supply h) (host : Option Nat) :
    (∃ final, Runs p.dispatch h (Runner.script p.realm (.points src) host p.opts)
      final (.ok (.ok (.normal (some .undefined))))) ↔ Balanced src := by
  refine ⟨fun ⟨_,run⟩ => successful only run,fun valid => ?_⟩
  obtain ⟨final,run,_⟩ := execute p valid slot fresh host
  exact ⟨final,run⟩

theorem rejected_iff (r : Realm) (entry : Entry) (f : Features)
    (kind : entry = .script ∨ entry = .module) (only : ∀ x ∈ src, Mark x) :
    rejected entry f src ↔ ¬ Balanced src := by
  constructor
  · intro bad valid
    exact no_accepted (source_agreement entry f (within_marks only)) bad
      ((accepted_iff_balanced r entry f kind only).mpr valid)
  · intro bad
    rcases rejection_iff_no_refined_tree.mpr
      (mt (parsed_iff_balanced entry f only).mp bad) with h|h
    · exact .inl h
    · exact .inr (.inl h)

theorem script_error (p : Profile) (only : ∀ x ∈ src, Mark x) :
    Runs p.dispatch h (parseScript p.realm (.points src) host p.opts)
        final (.ok (.error errors)) ↔
      Reported p.realm h final errors ∧ ¬ Balanced src := by
  rw [scriptError_iff,← rejected_iff p.realm .script p.features (.inl rfl) only]
  refine and_congr_right fun _ => ⟨?_,.inl⟩
  rintro (bad | ⟨tree,ok,err⟩)
  · exact bad
  obtain ⟨_,compiled⟩ := (coverage p (within_marks only)).1.2 ok
  change scripts p tree = .error .syntaxError at err
  rw [compiled] at err
  contradiction

theorem module_error (p : Profile) (only : ∀ x ∈ src, Mark x) :
    Runs p.dispatch h (parseSourceModule p.realm (.points src) host p.opts)
        final (.ok (.error errors)) ↔
      Reported p.realm h final errors ∧ ¬ Balanced src := by
  rw [moduleError_iff,← rejected_iff p.realm .module p.features (.inr rfl) only]
  refine and_congr_right fun _ => ⟨?_,.inl⟩
  rintro (bad | ⟨tree,ok,err⟩)
  · exact bad
  obtain ⟨_,compiled⟩ := (coverage p (within_marks only)).2.2 ok
  change modules p tree = .error .syntaxError at err
  rw [compiled] at err
  contradiction

end Ecma262.Runtime.SourceDecision.Blocks
