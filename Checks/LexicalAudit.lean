import Ecma262.Grammar.LexicalAudit

namespace Checks.LexicalAudit
open Ecma262 Ecma262.Grammar Ecma262.Grammar.LexicalAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem identifierExceptions (c : Config) :
    lexical c .IdentifierStartChar [36] [] ∧ lexical c .IdentifierStartChar [95] [] ∧
    lexical c .IdentifierPartChar [36] [] ∧ lexical c .IdentifierPartChar [95] [] ∧
    lexical c .IdentifierPartChar [0x200c] [] ∧ lexical c .IdentifierPartChar [0x200d] [] ∧
    lexical c .IdentifierStartChar [0x1d49c] [] ∧ ¬lexical c .IdentifierStartChar [0xd800] [] ∧
    ¬lexical c .IdentifierStartChar [0x200d] [] := by
  refine ⟨allowed_char (start := true) _ _ rfl,allowed_char (start := true) _ _ rfl,
    allowed_char (start := false) _ _ rfl,allowed_char (start := false) _ _ rfl,
    allowed_char (start := false) _ _ rfl,allowed_char (start := false) _ _ rfl,
    allowed_char (start := true) _ _ rfl,?_,?_⟩
  · intro h
    have bad := (char_allowed (start := true) 0xd800 [] h).1
    contradiction
  · intro h
    have bad := (char_allowed (start := true) 0x200d [] h).1
    contradiction

/-- U+110000 exceeds the permitted range even with leading zeroes. -/
theorem tooLarge (c : Config) :
    ¬lexical c .UnicodeEscapeSequence [117,123,48,49,49,48,48,48,48,125] [] := by
  intro lex
  obtain ⟨_,p,_,value,_⟩ := unicodeEscape_value lex
    (chunk := [117,123,48,49,49,48,48,48,48,125]) rfl
  change none = some p at value
  contradiction

theorem surrogateEscape :
    unicodeEscape [117,68,56,48,48] = some 0xd800 ∧
    identifierCharAllowed true 0xd800 = false ∧ identifierCharAllowed false 0xd800 = false ∧
    unicodeEscape [117,123,49,68,52,57,67,125] = some 0x1d49c ∧
    identifierCharAllowed true 0x1d49c = true := by decide +kernel

theorem threeIn (g : Goal) :
    ¬Longest {} g [51,105,110] [51] [105,110] := by
  intro step
  have num : lexical {} .NumericLiteral [51,105,110] [105,110] := by
    refine ⟨Derivation.call (part := input [51]) (ts := input [105,110]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done⟩
    refine Derivation.call (part := input [51]) (ts := input [105,110]) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [51]) (ts := input [105,110]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.skip .done)
    refine Derivation.call (part := input [51]) (ts := input [105,110]) (r := ⟨[],_,.always⟩)
      (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
    exact .chars (ps := [51]) (ts := input [105,110]) rfl .done
  have bad := (step.afterNumeric num).1
  contradiction

theorem optionalChain (c : Config) :
    lexical c .InputElementDiv [63,46] [] := by
  refine ⟨Derivation.call (part := input [63,46]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [63,46]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  iterate 2 refine Derivation.call (part := input [63,46]) (ts := []) (r := ⟨[],_,.always⟩)
              (.head _) (by simp) ?_ rfl .done
  exact .chars (ps := [63,46]) (ts := []) rfl (.look rfl .done)

theorem noShorterQuestion (c : Config) :
    ¬Longest c .div [63,46] [63] [46] := by
  intro step
  exact Nat.not_succ_le_zero _ (step.maximal [] (optionalChain c))

theorem noChainBeforeDigit (c : Config) :
    ¬lexical c .OptionalChainingPunctuator [63,46,51] [51] := by
  rintro ⟨d⟩
  have sub : Derives c (bindArgs c (fun _ => false) [])
      [.chars [63,46],.look false [[.word DecimalDigit]]] (input [63,46,51]) (input [51]) := by
    generalize eq : input [63,46,51] = ts at d ⊢
    cases d with
    | call rule _ sub _ next =>
      change _ ∈ rulesOptionalChainingPunctuator at rule
      simp only [rulesOptionalChainingPunctuator,List.mem_singleton] at rule
      subst_vars
      cases next
      exact ⟨sub⟩
  obtain ⟨d⟩ := sub
  generalize eq : input [63,46,51] = ts at d
  cases d with
  | chars _ tail =>
    cases tail with
    | look test done => cases done; contradiction

def browser (strict : Bool) : Config := {annexB := true,strict}

theorem htmlOpen (strict : Bool) : lexical (browser strict) .Comment [60,33,45,45] [] := by
  refine ⟨Derivation.call (part := input [60,33,45,45]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done⟩
  refine Derivation.call (part := input [60,33,45,45]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact .chars (ps := [60,33,45,45]) (ts := []) rfl (.skip .done)

theorem htmlClose (strict : Bool) :
    lexical (browser strict) .Comment [13,10,45,45,62] [] ∧ containsLT [13,10,45,45,62] = true := by
  refine ⟨⟨Derivation.call (part := input [13,10,45,45,62]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done⟩,rfl⟩
  refine Derivation.call (part := input [13,10,45,45,62]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [13,10]) (ts := input [45,45,62]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) ?_ rfl ?_
  · exact .chars (ps := [13]) (ts := input [10,45,45,62]) rfl
      (.chars (ps := [10]) (ts := input [45,45,62]) rfl .done)
  · refine Derivation.call (part := input [45,45,62]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    exact .skip (.skip (.chars (ps := [45,45,62]) (ts := []) rfl (.skip .done)))

theorem moduleComments (cfg : Config) (moduleGoal : cfg.moduleGoal = true) :
    productions cfg .Comment = rulesComment ∧
    productions cfg .MultiLineComment = rulesMultiLineComment ∧
    productions cfg .InputElementHashbangOrRegExp = rulesInputElementHashbangOrRegExp ∧
    productions cfg .SingleLineHTMLOpenComment = [] ∧
    productions cfg .SingleLineHTMLCloseComment = [] ∧
    productions cfg .HTMLCloseComment = [] := by
  simp [productions,moduleGoal]

theorem noLegacyStatements (cfg : Config) (strict : cfg.strict = true) :
    productions cfg .IfStatement = rulesIfStatement ∧
    productions cfg .ForInOfStatement = rulesForInOfStatement := by
  simp [productions,strict]

theorem legacyStatements :
    productions (browser false) .IfStatement = rulesIfStatement ++ rulesIfStatement_B ∧
    productions (browser false) .ForInOfStatement = rulesForInOfStatement ++ rulesForInOfStatement_B :=
  ⟨rfl,rfl⟩

theorem asyncLookahead :
    let async := Token.mk [97,115,121,110,99] false []
    let fn := Token.mk [102,117,110,99,116,105,111,110] false []
    let look := [Look.word [async.text.map Fin.val],.noLT,.word [fn.text.map Fin.val]]
    ahead look [async,fn] = true ∧
    ahead look [async,{fn with lineBefore := true,leading := [10]}] = false ∧
    ahead look [async,{fn with text := fn.text ++ [115]}] = false :=
  ⟨rfl,rfl,rfl⟩

theorem semicolonRoles :
    ASI.childRole .forSeparator .LexicalDeclaration = .forSeparator ∧
    ASI.childRole .forSeparator .UsingDeclaration = .forSeparator ∧
    ASI.childRole .forSeparator .AwaitUsingDeclaration = .forSeparator ∧
    ASI.childRole .forSeparator .Initializer = .other ∧
    ASI.childRole .other .DoWhileStatement = .doWhileEnd ∧
    ASI.childRole .other .EmptyStatement = .emptyStatement := by decide +kernel

end Checks.LexicalAudit
