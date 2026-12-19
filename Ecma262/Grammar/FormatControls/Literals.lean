module

public import Ecma262.Grammar.FormatControls.Reads
public import Ecma262.Grammar.FormatControls.Whitespace
public import Ecma262.Grammar.Template

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {p : CodePoint} {c : Config} {n : NT}

private def ordinary (ws : List (List Nat))
    (rule : ⟨[],[.call .SourceCharacter []],.exclude ws⟩ ∈ productions c n)
    (ok : ws.contains [p.val] = false) : Reads c n [p] := by
  intro env body rest finish next
  refine Derivation.call (part := input [p]) (ts := rest) rule (by simp) ?_ ?_ next
  · exact Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done
  · change (!ws.contains [p.val]) = true
    rw [ok]; rfl

private def one {char : NT}
    (rule : ⟨[],[.call char [],.opt (.call n [])],.always⟩ ∈ productions c n)
    (read : Reads c char [p]) : Reads c n [p] := by
  intro env body rest finish next
  exact Derivation.call (part := input [p]) (ts := rest) rule (by simp)
    (read (.skip .done)) rfl next

private def enclosed {chars : NT} (l r : CodePoint)
    (rule : ⟨[],[.chars [l.val],.opt (.call chars []),.chars [r.val]],.always⟩ ∈ productions c n)
    (read : Reads c chars [p]) : Reads c n [l,p,r] := by
  intro env body rest finish next
  exact Derivation.call (part := input [l,p,r]) (ts := rest) rule (by simp)
    (.chars (ps := [l]) (ts := input [p,r] ++ rest) rfl
      (.take (read (.chars (ps := [r]) (ts := rest) rfl .done)))) rfl next

def double (c : Config) (cf : Plain p) : Reads c .StringLiteral [34,p,34] := by
  obtain ⟨high,ls,ps⟩ := cf
  exact enclosed 34 34 (chars := .DoubleStringCharacters) (.head _)
    (one (char := .DoubleStringCharacter) (.head _)
      (ordinary [[34],[92],[10],[13],[8232],[8233]] (.head _) (by simp;omega)))

def single (c : Config) (cf : Plain p) : Reads c .StringLiteral [39,p,39] := by
  obtain ⟨high,ls,ps⟩ := cf
  exact enclosed 39 39 (chars := .SingleStringCharacters) (.tail _ (.head _))
    (one (char := .SingleStringCharacter) (.head _)
      (ordinary [[39],[92],[10],[13],[8232],[8233]] (.head _) (by simp;omega)))

def templateChars (c : Config) (cf : Plain p) : Reads c .TemplateCharacters [p] := by
  obtain ⟨high,ls,ps⟩ := cf
  exact one (char := .TemplateCharacter) (.head _)
    (ordinary [[96],[92],[36],[10],[13],[8232],[8233]]
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp;omega))

def plain (c : Config) (cf : Plain p) : Reads c .NoSubstitutionTemplate [96,p,96] :=
  enclosed 96 96 (.head _) (templateChars c cf)

def last (c : Config) (cf : Plain p) : Reads c .TemplateTail [125,p,96] :=
  enclosed 125 96 (.head _) (templateChars c cf)

private def substitution (l : CodePoint)
    (rule : ⟨[],[.chars [l.val],.opt (.call .TemplateCharacters []),.chars [36,123]],.always⟩ ∈
      productions c n) (cf : Plain p) : Reads c n [l,p,36,123] := by
  intro env body rest finish next
  exact Derivation.call (part := input [l,p,36,123]) (ts := rest) rule (by simp)
    (.chars (ps := [l]) (ts := input [p,36,123] ++ rest) rfl
      (.take (templateChars c cf (.chars (ps := [36,123]) (ts := rest) rfl .done)))) rfl next

def head (c : Config) (cf : Plain p) : Reads c .TemplateHead [96,p,36,123] :=
  substitution 96 (.head _) cf

def middle (c : Config) (cf : Plain p) : Reads c .TemplateMiddle [125,p,36,123] :=
  substitution 125 (.head _) cf

def units (p : CodePoint) : JSString :=
  ⟨UTF16.encode p,by unfold UTF16.encode; split <;> simp⟩

private theorem validLength (p : CodePoint) : fromUnits (UTF16.encode p) = some (units p) :=
  dite_eq_left (units p).property

private def gather (below : List (Option Units)) : Option Units := do
  return (← below.mapM id).flatten

private def projected (p : CodePoint) : Option JSString :=
  gather [some [],gather [do return UTF16.encode (← asPoint p.val)],some []] >>= fromUnits

private theorem projection (p : CodePoint) : projected p = some (units p) := by
  rw [projected,Ecma262.Grammar.asPoint_coe]
  simp [gather,validLength]

theorem single_value (c : Config) (cf : Plain p) :
    stringSV (root (show Parse c .StringLiteral [] (input [39,p,39]) from single c cf .done)) =
      some (units p) := projection p

theorem double_value (c : Config) (cf : Plain p) :
    stringSV (root (show Parse c .StringLiteral [] (input [34,p,34]) from double c cf .done)) =
      some (units p) := projection p

private theorem raw (cf : Plain p) :
    (do let us ← some (Template.rawUnits [p]); fromUnits us) = some (units p) := by
  have high := cf.1
  simp [Template.rawUnits,Template.normalizeLines,show p.val ≠ 13 by omega,validLength]

def Preserved (t : Node) (p : CodePoint) :=
  tv t = some (units p) ∧ trv t = some (units p)

theorem template_values (c : Config) (cf : Plain p) :
    Preserved (root (show Parse c .NoSubstitutionTemplate [] (input [96,p,96])
      from plain c cf .done)) p ∧
    Preserved (root (show Parse c .TemplateHead [] (input [96,p,36,123])
      from head c cf .done)) p ∧
    Preserved (root (show Parse c .TemplateMiddle [] (input [125,p,36,123])
      from middle c cf .done)) p ∧
    Preserved (root (show Parse c .TemplateTail [] (input [125,p,96])
      from last c cf .done)) p :=
  ⟨⟨projection p,raw cf⟩,⟨projection p,raw cf⟩,⟨projection p,raw cf⟩,⟨projection p,raw cf⟩⟩

private def lineChars (c : Config) (cf : Plain p) : Reads c .SingleLineCommentChars [p] := by
  obtain ⟨high,ls,ps⟩ := cf
  exact one (char := .SingleLineCommentChar) (.head _)
    (ordinary [[10],[13],[8232],[8233]] (.head _) (by simp;omega))

private def line (a b : CodePoint)
    (rule : ⟨[],[.chars [a.val,b.val],.opt (.call .SingleLineCommentChars [])],.always⟩ ∈
      productions c n) (cf : Plain p) : Reads c n [a,b,p] := by
  intro env body rest finish next
  exact Derivation.call (part := input [a,b,p]) (ts := rest) rule (by simp)
    (.chars (ps := [a,b]) (ts := input [p] ++ rest) rfl
      (.take (lineChars c cf .done))) rfl next

private def wrap {child : NT} {ps : Source}
    (rule : ⟨[],[.call child []],.always⟩ ∈ productions c n)
    (read : Reads c child ps) : Reads c n ps := by
  intro env body rest finish next
  exact Derivation.call (part := input ps) (ts := rest) rule (by simp) (read .done) rfl next

private def block {chars : NT}
    (rule : ⟨[],[.chars [47,42],.opt (.call chars []),.chars [42,47]],.always⟩ ∈ productions c n)
    (read : Reads c chars [p]) : Reads c n [47,42,p,42,47] := by
  intro env body rest finish next
  exact Derivation.call (part := input [47,42,p,42,47]) (ts := rest) rule (by simp)
    (.chars (ps := [47,42]) (ts := input [p,42,47] ++ rest) rfl
      (.take (read (.chars (ps := [42,47]) (ts := rest) rfl .done)))) rfl next

def singleLine (c : Config) (cf : Plain p) : Reads c .Comment [47,47,p] :=
  wrap (child := .SingleLineComment) (by
    change _ ∈ (if c.annexB && !c.moduleGoal then rulesComment_B else rulesComment)
    split <;> exact .tail _ (.head _)) (line 47 47 (.head _) cf)

def hashbang (c : Config) (cf : Plain p) : Reads c .HashbangComment [35,33,p] :=
  line 35 33 (.head _) cf

/-- Annex B moves a one-line slash-star comment to a different
nonterminal. The unmodified grammar is used for modules. -/
def delimited (c : Config) (cf : Plain p) : Reads c .Comment [47,42,p,42,47] := by
  obtain ⟨high,ls,ps⟩ := cf
  by_cases web : (c.annexB && !c.moduleGoal) = true
  · have use (xs : List Rule) : (if c.annexB && !c.moduleGoal then xs else []) = xs :=
      ite_eq_left web
    refine wrap (child := .SingleLineDelimitedComment) ?_
      (block (chars := .SingleLineDelimitedCommentChars) ?_
        (one (char := .SingleLineNotAsteriskChar) ?_
          (ordinary [[42],[10],[13],[8232],[8233]] ?_ (by simp;omega))))
    · change _ ∈ (if c.annexB && !c.moduleGoal then rulesComment_B else rulesComment)
      rw [ite_eq_left web]
      exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    · change _ ∈ (if c.annexB && !c.moduleGoal then rulesSingleLineDelimitedComment else [])
      rw [use]; exact .head _
    · change _ ∈ (if c.annexB && !c.moduleGoal then rulesSingleLineDelimitedCommentChars else [])
      rw [use]; exact .head _
    · change _ ∈ (if c.annexB && !c.moduleGoal then rulesSingleLineNotAsteriskChar else [])
      rw [use]; exact .head _
  · refine wrap (child := .MultiLineComment) ?_
      (block (chars := .MultiLineCommentChars) ?_
        (one (char := .MultiLineNotAsteriskChar) (.head _)
          (ordinary [[42]] (.head _) (by simp;omega))))
    · change _ ∈ (if c.annexB && !c.moduleGoal then rulesComment_B else rulesComment)
      rw [ite_eq_right web]; exact .head _
    · change _ ∈ (if c.annexB && !c.moduleGoal then rulesMultiLineComment_B else rulesMultiLineComment)
      rw [ite_eq_right web]; exact .head _

theorem comments (c : Config) (cf : Plain p) (tail : Source) :
    lexical c .Comment ([47,47,p] ++ tail) tail ∧
    lexical c .Comment ([47,42,p,42,47] ++ tail) tail ∧
    lexical c .HashbangComment ([35,33,p] ++ tail) tail :=
  ⟨readsLexical (singleLine c cf) tail,readsLexical (delimited c cf) tail,
   readsLexical (hashbang c cf) tail⟩

end Ecma262.Grammar.FormatControls
