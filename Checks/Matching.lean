import Ecma262.Runtime.Builtins
import Checks.RegExpLiteral
import Checks.RegExpEscape

namespace Checks.Matching
open Ecma262 Ecma262.RegExp Ecma262.Runtime
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m : Mode} {d : Direction}

theorem exhausted (body : Matcher m d) (input : List m.Character)
    (x : MatchState input.length) (k : Continuation d x) :
    repeatMatcher body i n greedy input 0 (some 0) x k = k x (d.refl _) := by
  rw [repeatMatcher]
  rfl

theorem empty_star (input : List m.Character) (x : MatchState input.length)
    (k : Continuation d x) (i n : Nat) (greedy : Bool) :
    repeatMatcher (m := m) emptyMatcher i n greedy input 0 none x k = k x (d.refl _) := by
  rw [repeatMatcher]
  cases greedy <;> simp [emptyMatcher,clearCaptures]

theorem capture_clearing (a b c e : Option (CaptureRange n)) (i : Nat) (hi : i ≤ n) :
    (clearCaptures ⟨i,hi,[a,b,c,e]⟩ 1 2).captures = [a,none,none,e] := by rfl

def record : Record .bmp := {capturingGroupsCount := 1}

def a (d : Direction) : Matcher .bmp d := literalMatcher record 97
def b (d : Direction) : Matcher .bmp d := literalMatcher record 98
def ab (d : Direction) : Matcher .bmp d := matchSequence (a d) (b d)

theorem backtrack_to_second :
    (compilePattern record (thenMatch (matchTwoAlternatives (ab .forward) (a .forward))
      (b .forward)) [97,98] 0 (by decide)).map (Except.map MatchState.index) = some (.ok 2) := by rfl

theorem backward_order :
    (runMatcher (ab .backward) [97,98] ⟨2,by decide,[none]⟩).map (Except.map MatchState.index) = some (.ok 0) := by rfl

theorem lookbehind_captures :
    compilePattern record (lookaround (capture 0 (ab .backward)) true) [97,98] 2 (by decide) =
      some (.ok ⟨2,by decide,[some ⟨0,2,by decide,by decide⟩]⟩) := by rfl

theorem negative_lookahead :
    compilePattern record (lookaround (capture 0 (a .forward)) false) [98] 0 (by decide) =
      some (.ok ⟨0,by decide,[none]⟩) := by rfl

/-- The first successful lookahead captures "a". A later failure at
the end assertion cannot reopen the lookahead to choose "ab". -/
theorem atomic_lookahead :
    compilePattern record
      (thenMatch (lookaround (capture 0 (matchTwoAlternatives (a .forward) (ab .forward))) true)
        (thenMatch (backreferenceMatcher record [1]) (endAssertion record)))
      [97,98] 0 (by decide) = none := by rfl

theorem backreference_case_fold :
    let ic := {record with ignoreCase := true}
    (compilePattern ic (thenMatch (capture 0 (a .forward)) (backreferenceMatcher ic [1]))
      [97,65] 0 (by decide)).map (Except.map MatchState.index) = some (.ok 2) := by rfl

theorem undefined_backreference :
    compilePattern record (backreferenceMatcher record [1]) [] 0 (by decide) =
      some (.ok ⟨0,by decide,[none]⟩) := by rfl

theorem inline_modifier_scope :
    (updateModifiers (m := .bmp) {record with dotAll := true} [105,109] [115]) =
      {record with ignoreCase := true,multiline := true} := by rfl

theorem unequal_modes :
    let s : JSString := ⟨[55357,56832,97],by decide⟩
    advanceStringIndex s 0 true = 2 ∧ advanceStringIndex s 0 false = 1 ∧
    getStringIndex s 1 = 2 ∧ getStringIndex s 2 = 3 ∧ getStringIndex s 10 = 3 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem invalid_literal_before_execution (δ : Dispatch) (h : Heap) (annexB : Bool) :
    let bad := Grammar.root (RegExpLiteral.expression RegExpLiteral.emptyGroup
      (RegExpLiteral.addFlag RegExpLiteral.globalFlag 103 rfl))
    Runs δ h (validateLiterals annexB bad) h (.error (.fault .syntaxError)) := by
  intro bad
  refine .step (.invalidLiteral ?_) .done
  exact ⟨[40,41],[103,103],rfl,.inl rfl⟩

/-- The literal lowers to its RegularExpressionLiteral node, which evaluates
by RegExpCreate with the pattern and flags of its source text. -/
theorem translated_literal (r : Realm) :
    ∃ literal, ScriptSyntax.translateBody r {} {} RegExpLiteral.groupNode =
      .ok (ScriptSyntax.ofPart (Runtime.Syntax.result (.regExp literal))) ∧
      (IR.Code.regExp literal).denote r = (do
        return .value (← (do
          return .object (← regExpCreate r (.string (lit "()")) (.string JSString.empty)) :
            Program Value))) :=
  ⟨_,rfl,rfl⟩

theorem parse_to_match (δ : Dispatch) (h : Heap) :
    let s := RegExpEscape.dotSlots
    Runs δ h (Program.issue (.matchPattern s (lit "ab") 1)) h (.ok (some ⟨2,[]⟩)) := by
  exact .step (.matchPattern rfl) .done

theorem escaped_source_stable (δ : Dispatch) (h : Heap)
    (prior : h.escapedPatterns RegExpEscape.dot JSString.empty = none) :
    let s := RegExpEscape.dotSlots
    ∃ next, Executes δ h (.escapePattern s) next (.ok RegExpEscape.dot) ∧
      next.escapedPatterns RegExpEscape.dot JSString.empty = some RegExpEscape.dot := by
  intro s
  refine ⟨_,.escapePattern RegExpEscape.dot_escapes_to_itself ?_,?_⟩
  · intro value old
    change h.escapedPatterns RegExpEscape.dot JSString.empty = some value at old
    rw [prior] at old
    contradiction
  · simp [s,RegExpEscape.dotSlots]

theorem invalid_flags (r : Realm) (obj : ObjectId) :
    regExpInitialize r obj .undefined (.string (lit "gg")) = .raise .syntaxError := by rfl

theorem nongeneric_escape (r : Realm) (fn : ObjectId) (self : Value) :
    builtinCall r fn (.regExpMethod .escape) self [.null] = .raise .typeError := rfl

end Checks.Matching
