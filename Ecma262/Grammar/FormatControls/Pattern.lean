module

public import Ecma262.Grammar.FormatControls.Literals
public import Ecma262.Grammar.RegExpLiteral

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FormatControls

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {p : CodePoint} {c : Config}

/-- A format control is an ordinary nonterminator in every lexical
position in a regular expression body, including a character class. -/
def nonTerminator (c : Config) (cf : Plain p) : Reads c .RegularExpressionNonTerminator [p] := by
  obtain ⟨high,ls,ps⟩ := cf
  intro env body rest finish next
  refine Derivation.call (part := input [p]) (ts := rest)
    (r := ⟨[],_,.exclude [[10],[13],[8232],[8233]]⟩) (.head _) (by simp) ?_ ?_ next
  · exact Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done
  · simp [Condition.holds,spelling,input]; omega

private def patternChar {n : NT} (ws : List (List Nat))
    (rule : ⟨[],[.call .RegularExpressionNonTerminator []],.exclude ws⟩ ∈ productions c n)
    (cf : Plain p) (ok : ws.contains [p.val] = false) : Reads c n [p] := by
  intro env body rest finish next
  refine Derivation.call (part := input [p]) (ts := rest) rule (by simp)
    (nonTerminator c cf .done) ?_ next
  change (!ws.contains [p.val]) = true
  rw [ok]; rfl

def firstChar (c : Config) (cf : Plain p) : Reads c .RegularExpressionFirstChar [p] := by
  have high := cf.1
  intro env body rest finish next
  exact patternChar (c := c) (n := .RegularExpressionFirstChar) [[42],[92],[47],[91]] (.head _) cf (by simp;omega) next

def nextChar (c : Config) (cf : Plain p) : Reads c .RegularExpressionChar [p] := by
  have high := cf.1
  intro env body rest finish next
  exact patternChar (c := c) (n := .RegularExpressionChar) [[92],[47],[91]] (.head _) cf (by simp;omega) next

def classChar (c : Config) (cf : Plain p) : Reads c .RegularExpressionClassChar [p] := by
  have high := cf.1
  intro env body rest finish next
  exact patternChar (c := c) (n := .RegularExpressionClassChar) [[93],[92]] (.head _) cf (by simp;omega) next

/-- The flag u makes the single source code point one pattern
character even when its UTF-16 representation has two code units. -/
def regexp (c : Config) (cf : Plain p) : Reads c .RegularExpressionLiteral [47,p,47,117] := by
  intro env body rest finish next
  refine Derivation.call (part := input [47,p,47,117]) (ts := rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl next
  refine .chars (ps := [47]) (ts := input [p,47,117] ++ rest) rfl ?_
  refine Derivation.call (part := input [p]) (ts := input [47,117] ++ rest)
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl ?_
  · exact firstChar c cf (Derivation.call (part := []) (ts := input [47,117] ++ rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl .done)
  · refine .chars (ps := [47]) (ts := input [117] ++ rest) rfl ?_
    refine Derivation.call (part := input [117]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := []) (ts := input [117] ++ rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) .done rfl ?_
    refine Derivation.call (part := input [117]) (ts := rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [117]) (ts := rest)
      (r := ⟨[],_,.always⟩) (.head _) (by simp) (.char rfl .done) rfl .done

open RegExp.PatternGrammar

private def unicodeParse (annexB : Bool) (cf : Plain p) :
    Parse (config annexB true true 0) .Pattern (arguments true false true) (input [p]) := by
  have high := cf.1
  iterate 2 refine Derivation.call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := []) (ts := input [p]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine Derivation.call (part := input [p]) (ts := [])
    (r := ⟨[],[.call .Atom [.pass .UnicodeMode,.pass .UnicodeSetsMode,.pass .NamedCaptureGroups]],.always⟩)
    (by cases annexB <;> exact .tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine Derivation.call (part := input [p]) (ts := []) (r := ⟨[],_,.exclude SyntaxCharacter⟩)
    (.head _) (by simp) ?_ ?_ .done
  · exact Derivation.call (part := input [p]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.char rfl .done) rfl .done
  · simp [spelling,input,Condition.holds,SyntaxCharacter]
    omega

theorem unicodePattern (annexB : Bool) (cf : Plain p) :
    RegExp.ParsePattern annexB [p] true false (some (root (unicodeParse annexB cf))) := by
  have first : ordered (unicodeParse annexB cf) := by
    simp [unicodeParse,ordered,firstMatch,orderedChoice,config]
  cases annexB <;> exact ⟨0,_,ordered_recursively _ first,rfl,rfl,rfl⟩

def regexpTree (c : Config) (cf : Plain p) :=
  root (show Parse c .RegularExpressionLiteral [] (input [47,p,47,117]) from regexp c cf .done)

theorem regexp_values (c : Config) (cf : Plain p) :
    RegExp.literalText (regexpTree c cf) = some ([p],[117]) ∧
    RegExp.isValidRegularExpressionLiteral c.annexB (regexpTree c cf) := by
  have matched : RegExp.literalText (regexpTree c cf) = some ([p],[117]) := by
    change (show Option (Source × Source) from do
      guard (true && true)
      guard (!([p] : Source).isEmpty &&
        (show Source from [47,p,47,117]) == [47,p,47,117])
      return ([p],[117])) = _
    simp; rfl
  exact ⟨matched,[p],[117],matched,rfl,_,rfl,unicodePattern c.annexB cf⟩

theorem flag_exclusion (cf : Plain p) (mem : p ∈ flags) :
    RegExp.literalFlagsValid flags = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 p mem
  have high := cf.1
  simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert high <;> decide

end Ecma262.Grammar.FormatControls
