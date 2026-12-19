import Ecma262.Grammar.RegExpLiteral
import Checks.RegExpStatic

namespace Checks.RegExpLiteral
open Ecma262 Ecma262.Grammar Ecma262.RegExp

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev Lexical (nt : NT) (source : Source) :=
  ∀ {env more} (rest) {finish}, Derivation {} (productions {}) env more rest finish →
    Derivation {} (productions {}) env (.call nt [] :: more) (input source ++ rest) finish

def noFlags : Lexical .RegularExpressionFlags [] := by
  intro env more rest finish next
  exact Derivation.call (part := []) (ts := rest) (r := ⟨[],[],.always⟩)
    (.head _) (by simp) .done rfl next

def addFlag {flags : Source} (prev : Lexical .RegularExpressionFlags flags)
    (p : CodePoint) (identifier : ID_Continue p.val = true) :
    Lexical .RegularExpressionFlags (flags ++ [p]) := by
  intro env more rest finish next
  refine Derivation.call (part := input (flags ++ [p])) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  simp only [input,List.map_append,List.append_assoc]
  refine prev (input [p] ++ rest) ?_
  refine Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := input [p]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.char (p := p) identifier .done) rfl .done

def emptyGroup : Lexical .RegularExpressionBody [40,41] := by
  intro env more rest finish next
  refine Derivation.call (part := input [40,41]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := input [40]) (ts := input [41] ++ rest) (r := ⟨[],_,_⟩)
    (.head _) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := input [40]) (ts := input [41] ++ rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [40]) (ts := input [41] ++ rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.char (p := 40) rfl .done) rfl .done
  · refine Derivation.call (part := input [41]) (ts := rest) (r := ⟨[],_,_⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl .done
    refine Derivation.call (part := []) (ts := input [41] ++ rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) .done rfl ?_
    refine Derivation.call (part := input [41]) (ts := rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [41]) (ts := rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [41]) (ts := rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.char (p := 41) rfl .done) rfl .done

def escapedSlash : Lexical .RegularExpressionBody [92,47] := by
  intro env more rest finish next
  refine Derivation.call (part := input [92,47]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := input [92,47]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := input [92,47]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [92]) rfl ?_) rfl .done
    refine Derivation.call (part := input [47]) (ts := rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [47]) (ts := rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.char (p := 47) rfl .done) rfl .done
  · exact Derivation.call (part := []) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done

def literalToken (pattern modifiers : Source) : Token :=
  ⟨[47] ++ pattern ++ [47] ++ modifiers,true,[10,32]⟩

variable {pattern modifiers : Source}

def literal (body : Lexical .RegularExpressionBody pattern)
    (flags : Lexical .RegularExpressionFlags modifiers) (env : Env) :
    Derivation {} (productions {}) env [.call .RegularExpressionLiteral []]
      (input (literalToken pattern modifiers).text) [] := by
  rw [← List.append_nil (input (literalToken pattern modifiers).text)]
  refine Derivation.call (part := input (literalToken pattern modifiers).text) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  simp only [literalToken,input,List.map_append,List.append_assoc,List.append_nil]
  refine .chars (ps := [47]) (ts := input pattern ++ (input [47] ++ input modifiers)) rfl ?_
  refine body (input [47] ++ input modifiers) ?_
  refine .chars (ps := [47]) (ts := input modifiers) rfl ?_
  simpa using flags (env := bindArgs {} env []) [] (more := []) .done

def expression (body : Lexical .RegularExpressionBody pattern)
    (flags : Lexical .RegularExpressionFlags modifiers) :
    Parse {} .PrimaryExpression [] [literalToken pattern modifiers] := by
  refine Derivation.call (part := [literalToken pattern modifiers]) (ts := [])
    (r := ⟨[],[.token .RegularExpressionLiteral []],.always⟩)
    ?_ (by simp) (.token (t := literalToken pattern modifiers) (literal body flags _) .done) rfl .done
  iterate 10 refine List.Mem.tail _ ?_
  exact .head _

def lexicalRoot : Parse {} .RegularExpressionLiteral [] (input [47,40,41,47]) :=
  literal emptyGroup noFlags _

def groupNode := root (expression emptyGroup noFlags)
def globalFlag : Lexical .RegularExpressionFlags [103] := addFlag noFlags 103 (by rfl)

theorem body_and_flags :
    bodyText (root lexicalRoot) = some [40,41] ∧ flagText (root lexicalRoot) = some [] ∧
    literalText groupNode = some ([40,41],[]) := by exact ⟨rfl,rfl,rfl⟩

theorem escaped_delimiter :
    (root (expression escapedSlash globalFlag)).regExpLiteral =
      some (⟨[92,47],by decide⟩,⟨[103],by decide⟩) := by rfl

theorem captures_accepted : isValidRegularExpressionLiteral false groupNode := by
  exact ⟨[40,41],[],rfl,rfl,root RegExpStatic.parsed,rfl,RegExpStatic.parse_group⟩

theorem accepted_no_early_error : ¬ literalEarlyError false groupNode := by
  exact fun e => literal_disjoint false e captures_accepted

theorem duplicate_flag (annexB : Bool) :
    literalEarlyError annexB (root (expression emptyGroup (addFlag globalFlag 103 rfl))) := by
  exact ⟨[40,41],[103,103],rfl,.inl rfl⟩

theorem identifier_but_not_modifier (annexB : Bool) :
    literalEarlyError annexB (root (expression emptyGroup (addFlag noFlags 122 rfl))) := by
  exact ⟨[40,41],[122],rfl,.inl rfl⟩

theorem unicode_conflict (annexB : Bool) :
    literalEarlyError annexB
      (root (expression emptyGroup (addFlag (addFlag noFlags 117 rfl) 118 rfl))) := by
  refine ⟨[40,41],[117,118],rfl,.inr ⟨rfl,?_⟩⟩
  exact (RegExpStatic.rejects_both_flags annexB [40,41]).1

theorem bmp_splits_astral :
    literalPatternText [128512] false false = [55357,56832] ∧
    literalPatternText [128512] true false = [128512] ∧
    literalPatternText [128512] false true = [128512] := by exact ⟨rfl,rfl,rfl⟩

theorem unicode_preserves_original_surrogate_code_points :
    literalPatternText [55357,56832] true false = [55357,56832] := rfl

def classContainingSlash : Lexical .RegularExpressionBody [91,47,93] := by
  intro env more rest finish next
  refine Derivation.call (part := input [91,47,93]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := input [91,47,93]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl ?_
  · refine Derivation.call (part := input [91,47,93]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [91]) rfl ?_) rfl .done
    refine Derivation.call (part := input [47]) (ts := input [93] ++ rest) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.chars (ps := [93]) rfl .done)
    refine Derivation.call (part := []) (ts := input [47,93] ++ rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl ?_
    refine Derivation.call (part := input [47]) (ts := input [93] ++ rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    refine Derivation.call (part := input [47]) (ts := input [93] ++ rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) ?_ rfl .done
    exact Derivation.call (part := input [47]) (ts := input [93] ++ rest) (r := ⟨[],_,_⟩)
      (.head _) (by simp) (.char (p := 47) rfl .done) rfl .done
  · exact Derivation.call (part := []) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl .done

theorem class_slash_is_not_a_delimiter :
    literalText (root (expression classContainingSlash (addFlag globalFlag 105 rfl))) =
      some ([91,47,93],[103,105]) := by rfl

theorem unrecognized_is_not_rejection (b : Bool) (n : Node) (miss : literalText n = none) :
    ¬ literalEarlyError b n ∧ ¬ isValidRegularExpressionLiteral b n := by
  simp [literalEarlyError,isValidRegularExpressionLiteral,miss]

theorem valid_flags_iff (flags : Source) :
    literalFlagsValid flags = true ↔
      (∀ p ∈ flags, p ∈ ([100,103,105,109,115,117,118,121] : Source)) ∧ flags.Nodup := by
  simp [literalFlagsValid]

end Checks.RegExpLiteral
