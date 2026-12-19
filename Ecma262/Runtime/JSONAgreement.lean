module

public import Ecma262.Runtime.JSONAgreement.Induction
public import Ecma262.Grammar.JSONReader
public import Ecma262.Runtime.SourceRejection

@[expose] public section

namespace Ecma262.Runtime.JSONAgreement
open Grammar JSON ASI

variable {choice : NumericText.Choice} {s : JSString} {tree : Tree} {node : Node}

/-- The successful ECMA-404 parse fixes the fully refined Script tree.
The alternative parses need not have passed any early-error checks. -/
theorem document_unique (doc : Parser.document choice s = some tree) : Unique s :=
  reduce doc (unique_body choice s tree)

/-- Uniqueness concerns the actual refined node, including token spans,
trivia, lexical subtrees and supplemental parsing. It is independent of
the numerical conversion policy used to exhibit an ECMA-404 derivation. -/
theorem unique (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s)) : Unique s := by
  obtain ⟨_,doc⟩ := (JSONText.exact (fun _ _ => false) s).mpr text
  exact document_unique doc

/-- Every fully refined parse is precisely the output of the verified
reader, which also supplies a witness for the reverse implication. -/
theorem canonical (reader : JSONReader.Parsed choice s) :
    RefinedText {} .Script [] (Script.wrapped s) node ↔ node = reader.refined := by
  exact ⟨fun actual => document_unique reader.document actual reader.derived,
    fun eq => eq.symm ▸ reader.derived⟩

theorem unique_parse (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    ∃ x, RefinedText {} .Script [] (Script.wrapped s) x ∧
      ∀ y, RefinedText {} .Script [] (Script.wrapped s) y → y = x := by
  obtain ⟨tree,doc⟩ := (JSONText.exact (fun _ _ => false) s).mpr text
  let reader := (JSONReader.accepted _ _ doc).val
  exact ⟨reader.refined,reader.derived,fun _ => (canonical reader).mp⟩

/-- Projection preserves the complete source-bearing tree at every
rounding choice, even if the input script was obtained with another. -/
theorem projection (choice : NumericText.Choice) (text : JSONText.Text (UTF16.stringToCodePoints s))
    (parsed : RefinedText {} .Script [] (Script.wrapped s) node) :
    Script.project choice node = Parser.document choice s := by
  obtain ⟨_,doc⟩ := (JSONText.exact choice s).mpr text
  let x := (JSONReader.accepted _ _ doc).val
  rw [(canonical x).mp parsed,x.projections.2,x.document]

/-- Agreement for the ordinary Script early-error checker. This does
not assert acceptance as an ordinary Script, since duplicate prototype
setters are treated differently outside ParseJSON. -/
theorem agreement (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s)) :
    SourceRejection.Agreement .script {} (Script.wrapped s) := by
  apply SourceRejection.unique_agreement
  intro x y a b
  exact unique s text a b

theorem derived (r : Realm) (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s))
    (parsed : RefinedText {} .Script [] (Script.wrapped s) node) :
    ∃ t, Script.Derived r s node t := by
  obtain ⟨tree,doc⟩ := (JSONText.exact r.options.roundUp s).mpr text
  exact ⟨tree,(document_unique doc).derived doc parsed⟩

/-- For any refined parse, ParseJSON can retain its Script node through
evaluation and read back its source-bearing tree afterwards. -/
theorem evaluate (r : Realm) (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s))
    (parsed : RefinedText {} .Script [] (Script.wrapped s) node) :
    Program.bind (Script.evaluate r node) (Script.readBack r.options.roundUp) = parseJSON r s := by
  obtain ⟨_,d⟩ := derived r s text parsed
  exact Script.projected d.projects d.doc

/-- Includes all reviver and snapshot effects under the JSON-specific
literal evaluation rules, without a deterministic dispatch hypothesis. -/
theorem parse (r : Realm) (s : JSString) (text : JSONText.Text (UTF16.stringToCodePoints s))
    (parsed : RefinedText {} .Script [] (Script.wrapped s) node) (reviver : Value) :
    JSON.parse r (.string s) reviver = Script.parseFromScript r node reviver := by
  obtain ⟨_,d⟩ := derived r s text parsed
  exact d.parse reviver

/-- Rejection happens at ECMA-404 validation. A non-JSON input may still
have a Script parse, so uniqueness is asserted only in the valid branch. -/
theorem all_inputs (r : Realm) (s : JSString) :
    (¬JSONText.Text (UTF16.stringToCodePoints s) ∧
      ∀ reviver, JSON.parse r (.string s) reviver = .raise .syntaxError) ∨
    ∃ node t, Script.Derived r s node t ∧
      ∀ other, RefinedText {} .Script [] (Script.wrapped s) other →
        other = node ∧ ∀ reviver, JSON.parse r (.string s) reviver =
          Script.parseFromScript r other reviver := by
  rcases Script.all_inputs r s with bad | ⟨node,t,d,revive⟩
  · exact .inl bad
  refine .inr ⟨node,t,d,fun other actual => ?_⟩
  cases unique s d.text d.parsed actual
  exact ⟨rfl,revive⟩

end Ecma262.Runtime.JSONAgreement
