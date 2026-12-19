module

public import Ecma262.Runtime.SourceRejection.Errors

@[expose] public section

namespace Ecma262.Runtime.SourceRejection
open Grammar Conformance SourceCode

variable {r : Realm} {opts : ScriptSyntax.Options} {h : Heap}
    {entry : Entry} {features : Features} {src : Source} {problem : Node → Prop}

/-- Even when parse trees are not unique, an accepted tree and another
complete parse of the same source must not disagree on early errors. -/
def Agreement (entry : Entry) (features : Features) (src : Source) : Prop :=
  ∀ {t u}, Accepted entry features src t →
    ASI.RefinedText (entry.config features) entry.goal [] src u →
    check entry features u ≠ .error .syntaxError ∧
      ∀ l ∈ regularExpressions u, ¬RegExp.literalEarlyError features.annexB l

theorem accepted_no_error (ok : Accepted entry features src t) :
    check entry features t ≠ .error .syntaxError ∧
      ∀ l ∈ regularExpressions t, ¬RegExp.literalEarlyError features.annexB l := by
  refine ⟨by simp [ok.errors],?_⟩
  intro l mem bad
  have valid : SourceSuccess.patterns features.annexB t := ok.patterns.2
  exact RegExp.literal_disjoint features.annexB bad (patterns_checked valid l mem)

theorem unique_agreement
    (unique : ∀ {t u}, ASI.RefinedText (entry.config features) entry.goal [] src t →
      ASI.RefinedText (entry.config features) entry.goal [] src u → t = u) :
    Agreement entry features src := by
  intro t u ok parse
  cases unique ok.parsed parse
  exact accepted_no_error ok

/-- The structural negative certificates exclude every accepted parse
directly. Only the early-error case needs agreement of alternative trees. -/
theorem no_accepted (agree : Agreement entry features src)
    (bad : rejected entry features src) : ¬∃ t, Accepted entry features src t := by
  rintro ⟨t,ok⟩
  rcases bad with fail|fail|fail|⟨u,parse,err|⟨l,mem,err⟩⟩
  · exact ok.parsed.derivation.excludes_failure fail
  · exact ok.parsed.excludes_supplemental fail
  · exact ok.parsed.derivation.excludes_rejection fail
  · exact (agree ok parse).1 err
  · exact (agree ok parse).2 l mem err

/-- These two independent, source-local properties mention only
grammar and translation, never Runs, a heap or a dispatch. -/
structure Consistent (entry : Entry) (features : Features) (src : Source)
    (problem : Node → Prop) : Prop where
  agree : Agreement entry features src
  safe : ∀ {t}, Accepted entry features src t → ¬problem t

theorem Consistent.excludes (ok : Consistent entry features src problem)
    (cause : Cause entry features src problem) :
    rejected entry features src ∧ (¬∃ t, Accepted entry features src t) := by
  rcases cause with bad|⟨_,accepted,err⟩
  · exact ⟨bad,no_accepted ok.agree bad⟩
  · exact False.elim (ok.safe accepted err)

theorem Consistent.of_excludes (exclude : Cause entry features src problem →
    ¬∃ t, Accepted entry features src t) : Consistent entry features src problem := by
  constructor
  · intro t u ok parse
    have impossible (err : check entry features u = .error .syntaxError ∨
        ∃ l ∈ regularExpressions u, RegExp.literalEarlyError features.annexB l) : False :=
      exclude (.inl (.inr (.inr (.inr ⟨u,parse,err⟩)))) ⟨t,ok⟩
    exact ⟨fun bad => impossible (.inl bad),fun l mem bad => impossible (.inr ⟨l,mem,bad⟩)⟩
  · intro t ok bad
    exact exclude (.inr ⟨t,ok,bad⟩) ⟨t,ok⟩

theorem scriptErrorsOnly (p : Profile)
    (valid : Consistent .script p.features src (ScriptError p.realm p.opts))
    (run : Runs p.dispatch h (parseScript p.realm (.points src) none p.opts) h' (.ok (.error errors))) :
    rejected .script p.features src ∧ (¬∃ t, Accepted .script p.features src t) ∧
      syntaxDiagnostic p.realm h' errors ∧ h'.scripts = h.scripts := by
  obtain ⟨reported,bad⟩ := scriptError run
  obtain ⟨err,none⟩ := valid.excludes bad
  exact ⟨err,none,reported.diagnostic,reported.scripts⟩

theorem moduleErrorsOnly (p : Profile)
    (valid : Consistent .module p.features src (ModuleError p.realm p.opts))
    (run : Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts) h'
      (.ok (.error errors))) :
    rejected .module p.features src ∧ (¬∃ t, Accepted .module p.features src t) ∧
      syntaxDiagnostic p.realm h' errors ∧ h'.modules = h.modules := by
  obtain ⟨reported,bad⟩ := moduleError run
  obtain ⟨err,none⟩ := valid.excludes bad
  exact ⟨err,none,reported.diagnostic,reported.modules⟩

/-- A fresh address also makes both grammar/translation conditions
necessary. The parser can really produce the diagnostic in either case. -/
theorem scriptErrorsOnly_iff (p : Profile) (fresh : h.objects o = none) :
    (∀ h' errors, Runs p.dispatch h (parseScript p.realm (.points src) none p.opts) h'
      (.ok (.error errors)) →
      rejected .script p.features src ∧ (¬∃ t, Accepted .script p.features src t) ∧
      syntaxDiagnostic p.realm h' errors ∧ h'.scripts = h.scripts) ↔
    Consistent .script p.features src (ScriptError p.realm p.opts) := by
  refine ⟨fun only => Consistent.of_excludes ?_,fun valid _ _ => scriptErrorsOnly p valid⟩
  intro cause
  have report : Reported p.realm h (diagnosed p.realm h o) {first := o} := ⟨fresh,rfl,rfl⟩
  exact (only _ _ (scriptError_iff.mpr ⟨report,cause⟩)).2.1

theorem moduleErrorsOnly_iff (p : Profile) (fresh : h.objects o = none) :
    (∀ h' errors, Runs p.dispatch h (parseSourceModule p.realm (.points src) none p.opts) h'
      (.ok (.error errors)) →
      rejected .module p.features src ∧ (¬∃ t, Accepted .module p.features src t) ∧
      syntaxDiagnostic p.realm h' errors ∧ h'.modules = h.modules) ↔
    Consistent .module p.features src (ModuleError p.realm p.opts) := by
  refine ⟨fun only => Consistent.of_excludes ?_,fun valid _ _ => moduleErrorsOnly p valid⟩
  intro cause
  have report : Reported p.realm h (diagnosed p.realm h o) {first := o} := ⟨fresh,rfl,rfl⟩
  exact (only _ _ (moduleError_iff.mpr ⟨report,cause⟩)).2.1

/-- Successful storage also follows from acceptance once translation
of that particular tree is known. Neither witness needs a fresh object. -/
theorem scriptStored {δ : Dispatch} {id : Nat}
    (ok : Accepted .script (sourceFeatures r opts) src tree)
    (compiled : ScriptSyntax.translatedScript r opts {annexB := r.browser} tree = .ok body)
    (fresh : h.scripts id = none) :
    ∃ h', Runs δ h (parseScript r (.points src) host opts) h' (.ok (.ok id)) ∧
      h'.scripts id = some ⟨r,tree,host⟩ := by
  have read : Runs δ h (parseScriptCode r (.points src) opts) h (.ok tree) := by
    apply afterAccepted (next := afterScript r opts) ok
    unfold afterScript
    rw [compiled]
    exact .done
  let record : ScriptRecord := ⟨r,tree,host⟩
  let h' : Heap := {h with
    scripts := fun i => if i = id then some record else h.scripts i
    importHistory := fun ref => if ref = .script id then {} else h.importHistory ref}
  have work : Runs δ h (do
      let t ← parseScriptCode r (.points src) opts
      Program.issue (.newScript ⟨r,t,host⟩)) h' (.ok id) :=
    Runs.bind_normal read (.step (.newScript fresh) .done)
  exact ⟨h',Runs.bind_normal work.capture .done,by simp [h',record]⟩

theorem moduleStored {δ : Dispatch} {id : ModuleId}
    (ok : Accepted .module (sourceFeatures r opts) src tree)
    (compiled : ModuleBody.compile r tree opts = .ok code)
    (fresh : h.modules id = none) :
    ∃ h', Runs δ h (parseSourceModule r (.points src) host opts) h' (.ok (.ok id)) ∧
      h'.modules id = some (SourceSuccess.record r host tree code) := by
  let h' := h.setModule id (SourceSuccess.record r host tree code)
  have work : Runs δ h (parseModule r src host opts) h' (.ok id) := by
    apply afterAccepted (next := afterModule r opts host) ok
    unfold afterModule
    rw [compiled]
    exact .step (.newModule fresh) .done
  exact ⟨h',Runs.bind_normal work.capture .done,by simp [h',Heap.setModule]⟩

/-- Remaining grammar/translation obligations. This is stronger than
diagnostic consistency alone because it also requires successful
translation, excluding unsupported fragments and string-limit gaps. -/
structure Coverage (p : Profile) : Prop where
  scriptAgreement : ∀ src, Agreement .script p.features src
  moduleAgreement : ∀ src, Agreement .module p.features src
  scripts : ∀ {src tree}, Accepted .script p.features src tree →
    ∃ body, ScriptSyntax.translatedScript p.realm p.opts {annexB := p.realm.browser} tree = .ok body
  modules : ∀ {src tree}, Accepted .module p.features src tree →
    ∃ code, ModuleBody.compile p.realm tree p.opts = .ok code

theorem sourceSupport {p : Profile} (coverage : Coverage p) (ext : Extensions)
    (obj : h.objects o = none) (sid : h.scripts s = none) (mid : h.modules m = none) :
    SourceSupport p ext h where
  script src tree ok := by
    obtain ⟨_,compiled⟩ := coverage.scripts ok
    obtain ⟨h',read,live⟩ := scriptStored (δ := p.dispatch) (host := none) ok compiled sid
    exact ⟨h',s,read,live⟩
  module src tree ok := by
    obtain ⟨code,compiled⟩ := coverage.modules ok
    obtain ⟨h',read,live⟩ := moduleStored (δ := p.dispatch) (host := none) ok compiled mid
    exact ⟨h',m,_,code.entries,ModuleBody.containsAwait tree,read,live,rfl,rfl⟩
  badScript _ bad := .inl (badScript p obj bad)
  badModule _ bad := .inl (badModule p obj bad)
  scriptErrorsOnly src _ _ := scriptErrorsOnly p ⟨coverage.scriptAgreement src,by
    intro t ok err
    obtain ⟨_,compiled⟩ := coverage.scripts ok
    unfold ScriptError at err
    rw [compiled] at err
    cases err⟩
  moduleErrorsOnly src _ _ := moduleErrorsOnly p ⟨coverage.moduleAgreement src,by
    intro t ok err
    obtain ⟨_,compiled⟩ := coverage.modules ok
    unfold ModuleError at err
    rw [compiled] at err
    cases err⟩
  scriptSuccess := SourceSuccess.scriptSuccess p ext h
  moduleSuccess := SourceSuccess.moduleSuccess p ext h

/-- Recover the translation of the exact accepted tree from the record
written by the parser. A different successful parse cannot stand in for it. -/
theorem necessary {p : Profile} {ext : Extensions}
    (parser : SourceSupport p ext h) (obj : h.objects o = none) : Coverage p where
  scriptAgreement src := ((scriptErrorsOnly_iff p obj).mp (parser.scriptErrorsOnly src)).agree
  moduleAgreement src := ((moduleErrorsOnly_iff p obj).mp (parser.moduleErrorsOnly src)).agree
  scripts := by
    intro src tree ok
    obtain ⟨after,id,run,live⟩ := parser.script src tree ok
    unfold parseScript at run
    obtain ⟨_,t,read,store⟩ := SourceSuccess.bind_ok (SourceSuccess.reported run)
    obtain ⟨_,_,compiled⟩ := SourceSuccess.script_code_translation read
    have stored : after.scripts id = some ⟨p.realm,t,none⟩ :=
      (SourceSuccess.issued store).2
    have same := congrArg ScriptRecord.code (Option.some.inj (stored.symm.trans live))
    change t = tree at same
    exact same ▸ compiled
  modules := by
    intro src tree ok
    obtain ⟨after,id,record,_,_,run,live,code,_⟩ := parser.module src tree ok
    obtain ⟨t,body,_,compiled,_,stored⟩ := SourceSuccess.source_module run
    have same := (congrArg ModuleRecord.code (Option.some.inj (stored.symm.trans live))).trans code
    simp only [SourceSuccess.record] at same
    cases same
    exact ⟨body,compiled⟩

theorem support_iff {p : Profile} {ext : Extensions}
    (obj : h.objects o = none) (sid : h.scripts s = none) (mid : h.modules m = none) :
    SourceSupport p ext h ↔ Coverage p :=
  ⟨fun parser => necessary parser obj,fun covered => sourceSupport covered ext obj sid mid⟩

end Ecma262.Runtime.SourceRejection
