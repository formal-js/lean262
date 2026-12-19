module

public import Ecma262.Grammar.JSONText.Scanner
public import Ecma262.Grammar.JSONText.Syntax
public import Ecma262.Grammar.JSONText.Raw

@[expose] public section

/- ECMA-404, 2nd edition, clauses 3–9
https://ecma-international.org/wp-content/uploads/ECMA-404_2nd_edition_december_2017.pdf

ECMA-262 #sec-ParseJSON, step-json-parse-validate. Text is the
choice-independent grammar. A Scan and an Expression additionally
retain the exact token spellings, decoded primitive values, and ordered
members of the resulting tree. -/
namespace Ecma262.Grammar.JSONText
open Ecma262.Runtime Ecma262.Runtime.JSON Ecma262.Runtime.JSON.Parser

theorem text_encoding (s : JSString) :
    Text (UTF16.stringToCodePoints s) ↔ Document s.val := by
  simp only [Text,UTF16.stringToCodePoints,List.flatMap_map,UTF16.scan_roundtrip]

theorem document_tree (choice : NumericText.Choice) (s : JSString) (t : Tree) :
    document choice s = some t ↔ ∃ ts, Scan choice s.val ts ∧ Expression ts t := by
  unfold document
  simp only [← Scanner.tokenize_exact,← Structure.exact_structure]
  cases tokenize choice s with
  | none => simp
  | some ts =>
    cases z : ts.foldlM consume (.root,[]) with
    | none => simp [z]
    | some result =>
      obtain ⟨ctx,stack⟩ := result
      cases ctx <;> cases stack <;> simp [z]

/-- Every syntactically valid JSON text is accepted, and conversely.
The equivalence holds for every choice permitted by RoundMVResult. -/
theorem exact (choice : NumericText.Choice) (s : JSString) :
    (∃ tree, document choice s = some tree) ↔ Text (UTF16.stringToCodePoints s) := by
  rw [text_encoding]
  constructor
  · rintro ⟨t,accepted⟩
    obtain ⟨ts,scan,expr⟩ := (document_tree _ _ _).mp accepted
    exact ⟨_,scan.lexical,expr.tags⟩
  · rintro ⟨ks,lex,value⟩
    obtain ⟨ts,tags,scan⟩ := lex.elaborate choice s.property
    obtain ⟨t,expr⟩ := value.elaborate tags
    exact ⟨t,(document_tree _ _ _).mpr ⟨ts,scan,expr⟩⟩

theorem rejected (choice : NumericText.Choice) (s : JSString) :
    document choice s = none ↔ ¬Text (UTF16.stringToCodePoints s) := by
  rw [← exact choice]
  cases document choice s <;> simp

theorem accept_independent (a b : NumericText.Choice) (s : JSString) :
    (document a s).isSome = (document b s).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Option.isSome_iff_exists,exact]

theorem invalid_throws (r : Realm) (s : JSString)
    (invalid : ¬Text (UTF16.stringToCodePoints s)) :
    parseJSON r s = .raise .syntaxError := by
  unfold parseJSON
  rw [(rejected _ _).mpr invalid]
  rfl

theorem valid_evaluates (r : Realm) (s : JSString)
    (valid : Text (UTF16.stringToCodePoints s)) :
    ∃ ts t, Scan r.options.roundUp s.val ts ∧ Expression ts t ∧
      parseJSON r s = (do return ⟨t,← evaluateTree r t⟩) := by
  obtain ⟨t,result⟩ := (exact r.options.roundUp s).mpr valid
  obtain ⟨ts,scan,expr⟩ := (document_tree _ _ _).mp result
  refine ⟨ts,t,scan,expr,?_⟩
  unfold parseJSON
  rw [result]
  rfl

end Ecma262.Grammar.JSONText
