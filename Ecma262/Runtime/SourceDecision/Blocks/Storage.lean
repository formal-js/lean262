module

public import Ecma262.Runtime.SourceDecision.Blocks.Accepted
public import Ecma262.Runtime.SourceDecision.Blocks.Balanced

@[expose] public section

namespace Ecma262.Runtime.SourceDecision.Blocks
open Grammar Grammar.ASI SourceCode Conformance
open SourceTranslation SourceAgreement.Blocks BlockExecution ScriptSyntax
open BlockText (Balanced Mark)

variable {n : Node} {p : Profile} {src : Source} {h : Heap} {host : Option Nat}

theorem accepted_iff_balanced (r : Realm) (entry : Entry) (f : Features)
    (kind : entry = .script ∨ entry = .module) (only : ∀ x ∈ src, Mark x) :
    (∃ t, Accepted entry f src t) ↔ Balanced src := by
  exact (exists_congr fun _ => accept_parse r (within_marks only) entry kind).trans
    (parsed_iff_balanced entry f only)

theorem unique (r : Realm) (entry : Entry) (f : Features)
    (kind : entry = .script ∨ entry = .module) (balanced : Balanced src) :
    ∃ n, Accepted entry f src n ∧ n.span = input src ∧
      ∀ t, Accepted entry f src t → t = n := by
  obtain ⟨tree,read,span⟩ := BlockText.parsed_span entry (entry.config f) balanced
  have within := within_marks balanced.marks
  exact ⟨tree,(accept_parse r within entry kind).mpr read,span,
    fun _ other => source_unique within other.parsed.text read.text⟩

def EmptyCode (r : Realm) (body : ScriptBody) : Prop :=
  (Quiet r (body.run r) ∨ body.run r = .done (.normal (some .undefined))) ∧
  body.lexical = [] ∧ body.variables = [] ∧ body.legacySites = []

theorem quiet_body (r : Realm) (opts : Options) (form : ScriptBlocks n) :
    ∃ body, Gives r opts n (.body body) ∧ closed body ∧ EmptyCode r body := by
  cases form with
  | empty =>
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,.inr rfl,rfl,rfl,rfl⟩
  | @body ts ρ us σ x items =>
    have ready := items.ready r opts
    cases ready with
    | body runs quiet _ compiled =>
      have result := (toItems items).body (ts := us) (ρ := σ) runs compiled
      have done := closed_list runs
      have all : ∀ stmt ∈ IR.Stmt.denoteAll r ((runs.map simple).map ScriptBody.code), Quiet r stmt := by
        simpa [List.map_map,Function.comp_def,simple] using quiet
      refine ⟨_,?_,done,.inl (.seq _ all),done.2.2.2.1,done.2.2.2.2,rfl⟩
      unfold Gives at *
      rw [Node.fold,Node.foldChildren,Node.foldChildren,result]
      rfl

theorem translate (p : Profile) (tree : Accepted .script p.features src n)
    (punct : punctuation n.span) :
    ∃ body, scripts p n = .ok body ∧ EmptyCode p.realm body := by
  obtain ⟨body,compiled,done,quiet⟩ := quiet_body p.realm p.opts (scriptForm tree.parsed.text punct)
  exact ⟨body,script_of_gives _ _ tree.parsed (script tree.parsed.text punct) compiled done,quiet⟩

theorem storeScript {id : Nat} (p : Profile) (valid : Balanced src) (fresh : h.scripts id = none) :
    ∃ tree body final, Accepted .script p.features src tree ∧ tree.span = input src ∧
      Runs p.dispatch h (parseScript p.realm (.points src) host p.opts) final (.ok (.ok id)) ∧
      final.scripts id = some ⟨p.realm,tree,host⟩ ∧ scripts p tree = .ok body ∧
      EmptyCode p.realm body := by
  obtain ⟨tree,ok,span,_⟩ := unique p.realm .script p.features (.inl rfl) valid
  have punct := from_source (by rfl) ok.parsed.text (within_marks valid.marks)
  obtain ⟨body,tr,quiet⟩ := translate p ok punct
  obtain ⟨final,run,held⟩ := SourceRejection.scriptStored (δ := p.dispatch) (host := host) ok tr fresh
  exact ⟨tree,body,final,ok,span,run,held,tr,quiet⟩

theorem storeModule {id : ModuleId} (p : Profile) (valid : Balanced src) (fresh : h.modules id = none) :
    ∃ tree code final, Accepted .module p.features src tree ∧ tree.span = input src ∧
      Runs p.dispatch h (parseSourceModule p.realm (.points src) host p.opts) final (.ok (.ok id)) ∧
      final.modules id = some (SourceSuccess.record p.realm host tree code) := by
  obtain ⟨tree,ok,span,_⟩ := unique p.realm .module p.features (.inr rfl) valid
  have punct := from_source (by rfl) ok.parsed.text (within_marks valid.marks)
  obtain ⟨final,code,run,held⟩ := SourceTranslation.store_module (host := host)
    ok (module ok.parsed.text punct) fresh
  exact ⟨tree,code,final,ok,span,run,held⟩

end Ecma262.Runtime.SourceDecision.Blocks
