module

public import Ecma262.Grammar.JSONScript.Refined

@[expose] public section

namespace Ecma262.Grammar.JSONScript
open ASI Runtime.JSON

theorem Certificate.sourceChecked (h : Certificate n) (script : n.symbol = some .Script) :
    SourceCode.checkMode .script {} n true = .ok () :=
  h.source.checked script h.stable h.refined h.prologue h.checked

/-- Construct a single witness to all of the lexical, syntactic, ASI,
supplemental parsing and expression early-error obligations for ParseJSON.
The checked node is exactly the refined Script whose projection recovers
the JSON tree, including all duplicate property definitions. -/
theorem certified_document (doc : Parser.document choice s = some tree) :
    ∃ (w : Script.Witness s) (refined : Node),
      Contextual w ∧ FullyRefines {} (root w.derivation) refined ∧
      RefinedText {} .Script [] (Script.wrapped s) refined ∧
      Script.project choice (root w.derivation) = some tree ∧
      Script.project choice refined = some tree ∧
      refined.symbol = some .Script ∧ Certificate refined := by
  obtain ⟨ts,scan,expr⟩ := (JSONText.document_tree _ _ _).mp doc
  obtain ⟨gs,tokens,lp,rp,semi,align,left,right,last,lexed,raw,steps⟩ :=
    tokenize_steps (s := s) scan
  obtain ⟨b,correct,done⟩ := Projection.correct_complete expr align (Projection.valid_scan scan)
  obtain ⟨p,new,ref,oldProject,newProject,cert⟩ :=
    Projection.wrap_certified left right last correct.2 done
  refine ⟨⟨{},rfl,gs,_,lexed.scan,p⟩,new,⟨rfl,lexed,steps p,raw⟩,ref,
    refined_text lexed (steps p) ref,oldProject,newProject,?_,cert⟩
  rw [← ref.refines.symbol]
  have script {ts : Stream} (q : Parse {} .Script [] ts) : (root q).symbol = some .Script := by
    cases q with
    | call _ _ _ _ next => cases next; rfl
  exact script p

theorem expression_agreement (r : Runtime.Realm) (s : JSString)
    (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ (w : Script.Witness s) (refined : Node) (tree : Tree),
      Contextual w ∧ FullyRefines {} (root w.derivation) refined ∧
      RefinedText {} .Script [] (Script.wrapped s) refined ∧
      SourceCode.checkMode .script {} refined true = .ok () ∧
      ValidExpressions {} false true refined ∧
      Parser.document r.options.roundUp s = some tree ∧
      Script.project r.options.roundUp (root w.derivation) = some tree ∧
      Script.project r.options.roundUp refined = some tree ∧
      Script.checked r s w = parseJSON r s := by
  obtain ⟨tree,doc⟩ := (JSONText.exact r.options.roundUp s).mpr text
  obtain ⟨w,refined,ctx,full,parsed,project,final,script,cert⟩ := certified_document doc
  exact ⟨w,refined,tree,ctx,full,parsed,cert.sourceChecked script,cert.valid,doc,project,final,
    Script.agree r s w tree project doc⟩

end Ecma262.Grammar.JSONScript
