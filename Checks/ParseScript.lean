import Ecma262.Runtime.SourceRejection
import Ecma262.Runtime.ParseScript
import Checks.ASI
import Checks.Dynamic

namespace Checks.ParseScript
open Ecma262 Ecma262.Runtime Ecma262.Grammar Checks.ASI
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable (r : Realm) (δ : Dispatch) (h : Heap) (id : Nat) (host : Option Nat)

def saved (h : Heap) (id : Nat) (record : ScriptRecord) : Heap :=
  {h with
    scripts := fun i => if i = id then some record else h.scripts i
    importHistory := fun ref => if ref = .script id then {} else h.importHistory ref}

def emptyRecord : ScriptRecord :=
  ⟨r,root (Dynamic.emptyParse {annexB := r.browser}),host⟩

private theorem recorded (fresh : h.scripts id = none) (text : SourceText) {tree : Node}
    (ok : SourceCode.Accepted .script (sourceFeatures r {}) text.pointsOf tree)
    (compiled : (ScriptSyntax.translatedScript r {} {annexB := r.browser} tree).isOk = true) :
    Runs δ h (parseScript r text host) (saved h id ⟨r,tree,host⟩) (.ok (.ok id)) := by
  have read : Runs δ h (parseScriptCode r text {}) h (.ok tree) := by
    apply SourceRejection.afterAccepted (next := SourceRejection.afterScript r {}) ok
    unfold SourceRejection.afterScript
    split
    · rename_i eq
      rw [eq] at compiled
      contradiction
    · exact .done
  have work : Runs δ h (do
      let t ← parseScriptCode r text {}
      Program.issue (.newScript ⟨r,t,host⟩)) (saved h id ⟨r,tree,host⟩) (.ok id) :=
    Runs.bind_normal read (.step (.newScript fresh) .done)
  exact Runs.bind_normal work.capture .done

theorem empty_script (fresh : h.scripts id = none) :
    Runs δ h (parseScript r (.string JSString.empty) host)
      (saved h id (emptyRecord r host)) (.ok (.ok id)) :=
  recorded r δ h id host fresh _ (SourceSuccess.accepted (Dynamic.emptySource _) rfl
    (SourceSuccess.pattern_coverage (by intro l m; cases m))) rfl

theorem empty_evaluation (live : h.scripts id = some (emptyRecord r host)) :
    Runs δ h (evaluateScriptRecord id) h (.ok (.normal (some .undefined))) :=
  .step (.readScript live) (.step .contexts (.step .replaceContexts (.step .replaceContexts .done)))

def debuggerTree := ASI.restoreSpans [false,true] (root SourceCheck.script)

theorem debugger_script (fresh : h.scripts id = none) (web : r.browser = false)
    (disabled : δ.host.debugAction = .done (.normal none)) :
    let h' := saved h id ⟨r,debuggerTree,host⟩
    Runs δ h (parseScript r (.points debuggerToken.text) host) h' (.ok (.ok id)) ∧
    h'.importHistory (.script id) = {} ∧
    Runs δ h' (evaluateScriptRecord id) h' (.ok (.normal (some .undefined))) := by
  intro h'
  have text : ASI.RefinedText {annexB := r.browser} .Script [] debuggerToken.text debuggerTree := by
    rw [web]
    refine .parsed (gs := [(false,false)]) (original := [debuggerToken]) ?_ SourceCheck.script
      (.copy (Checks.ASI.same_line _ _ _ _ _ rfl) (.eof SourceCheck.missing rfl)) ⟨.unchanged,rfl⟩
    exact .emit (inserted := false) (marks := [true]) (.inl rfl) (by simp)
      SourceCheck.whole SourceCheck.notTrivia (.eof (.inr rfl))
  have read : h'.scripts id = some ⟨r,debuggerTree,host⟩ := by simp [h',saved]
  have ok : SourceCode.Accepted .script (sourceFeatures r {}) debuggerToken.text debuggerTree :=
    SourceSuccess.accepted text rfl (SourceSuccess.pattern_coverage (by intro l m; cases m))
  refine ⟨recorded r δ h id host fresh _ ok rfl,by simp [h',saved],?_⟩
  refine .step (.readScript read) (.step .contexts (.step .replaceContexts ?_))
  refine .step (.debugAction (out := .normal none)
    (h' := {h' with contexts := scriptContext r id :: h'.contexts}) ?_) ?_
  · rw [disabled]
    exact .done
  exact .step .replaceContexts .done

theorem bad_source (source : Source) (bad : cannotParse {annexB := r.browser} .Script [] source)
    (err : ObjectId) (fresh : h.objects err = none) :
    Runs δ h (parseScript r (.points source) host)
      (h.set err (errorCell (r.errorProto (.native .syntaxError))))
      (.ok (.error ⟨err,[]⟩)) :=
  .step (.rejected bad) (.step (.alloc fresh) .done)

theorem bad_supplement (source : Source)
    (bad : SupplementalFailure {annexB := r.browser} .Script [] source)
    (err : ObjectId) (fresh : h.objects err = none) :
    Runs δ h (parseScript r (.points source) host)
      (h.set err (errorCell (r.errorProto (.native .syntaxError))))
      (.ok (.error ⟨err,[]⟩)) :=
  .step (.supplementalRejected bad) (.step (.alloc fresh) .done)

end Checks.ParseScript
