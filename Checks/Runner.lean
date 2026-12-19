import Ecma262.Runtime.Runner.Script
import Checks.Dynamic
import Checks.ASI

namespace Checks.Runner
open Ecma262 Ecma262.Runtime Ecma262.Runtime.Runner Ecma262.Grammar
open Checks.ASI

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def debuggerEntry : Entry :=
  ⟨{},.Script,[],debuggerToken.text,
    .parsed (ASI.restoreSpans [false,true] (root SourceCheck.script)) (by
      refine .parsed (gs := [(false,false)]) (original := [debuggerToken]) ?_ SourceCheck.script
        (.copy (Checks.ASI.same_line _ _ _ _ _ rfl) (.eof SourceCheck.missing rfl)) ⟨.unchanged,rfl⟩
      exact .emit (inserted := false) (marks := [true]) (.inl rfl) (by simp)
        SourceCheck.whole SourceCheck.notTrivia (.eof (.inr rfl)))⟩

def emptyEntry : Entry :=
  ⟨{},.Script,[],[],.parsed _ (Dynamic.emptySource _)⟩

theorem budget (δ : Dispatch) (h : Heap) (p : Program α) :
    evaluate δ 0 {} h p = .error "execution search exhausted" := rfl

theorem missing (δ : Dispatch) (h : Heap) :
    evaluate δ 3 {parses := [emptyEntry]} h
      (Program.issue (.parse {} .Script [] debuggerToken.text)) =
      .error "parser witness needed" := by rfl

theorem empty_result (p : RealmLayout.Policies) :
    let r := RealmLayout.realm {p with browser := false}
    ∃ h, Runs (ecmaDispatch r) Runner.empty (Runner.script r (.points []))
      h (.ok (.ok (.normal (some .undefined)))) := by
  intro r
  apply normal_sound (search := evaluate (ecmaDispatch r) 16 {parses := [emptyEntry]}
    Runner.empty (Runner.script r (.points [])))
  rfl

theorem inserted_semicolon (p : RealmLayout.Policies) :
    let r := RealmLayout.realm {p with browser := false}
    ∃ h, Runs (ecmaDispatch r) Runner.empty (Runner.script r (.points debuggerToken.text))
      h (.ok (.ok (.normal (some .undefined)))) := by
  intro r
  apply normal_sound (search := evaluate (ecmaDispatch r) 32 {parses := [emptyEntry,debuggerEntry]}
    Runner.empty (Runner.script r (.points debuggerToken.text)))
  rfl

end Checks.Runner
