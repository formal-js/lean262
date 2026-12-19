import Ecma262.Grammar.TemplateAudit
import Checks.PatternAudit

namespace Checks.TemplateLexicalAudit
open Ecma262.Runtime (lit)
open Ecma262 Ecma262.Grammar Ecma262.Grammar.TemplateAudit
open Checks.PatternAudit (thisT)
open Checks.ClassSyntax (MatchNT)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def invalid : Token := {text := [96,92,120,96]}
def head : Token := {text := [96,13,10,36,123]}
def mid : Token := {text := [125,92,13,10,36,123]}
def last : Token := {text := [125,36,96]}

abbrev Read (c : Config) (ρ : Env) (nt : NT) (t : Token) :=
  Derivation c (productions c) ρ [.call nt []] (input t.text) []

def readInvalid (c : Config) (ρ : Env) : Read c ρ .NoSubstitutionTemplate invalid := by
  refine Derivation.call (part := input invalid.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [96]) (ts := input [92,120,96]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [92,120]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [96]) (ts := []) rfl .done)
  refine Derivation.call (part := input [92,120]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.chars (ps := [92]) (ts := input [120,96]) rfl ?_) rfl (.skip .done)
  exact Derivation.call (part := input [120]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp)
    (.chars (ps := [120]) (ts := input [96]) rfl (.look rfl .done)) rfl .done

def crlf (c : Config) (ρ : Env) :
    Derivation c (productions c) ρ [.call .LineTerminatorSequence []]
      (input [13,10,36,123]) (input [36,123]) :=
  .call (part := input [13,10]) (ts := input [36,123]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)
    (.chars (ps := [13]) (ts := input [10,36,123]) rfl
      (.chars (ps := [10]) (ts := input [36,123]) rfl .done)) rfl .done

def readHead (c : Config) (ρ : Env) : Read c ρ .TemplateHead head := by
  refine Derivation.call (part := input head.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [96]) (ts := input [13,10,36,123]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [13,10]) (ts := input [36,123]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [36,123]) (ts := []) rfl .done)
  exact Derivation.call (part := input [13,10]) (ts := input [36,123]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp) (crlf c _) rfl (.skip .done)

def readMid (c : Config) (ρ : Env) : Read c ρ .TemplateMiddle mid := by
  refine Derivation.call (part := input mid.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [125]) (ts := input [92,13,10,36,123]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [92,13,10]) (ts := input [36,123]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [36,123]) (ts := []) rfl .done)
  refine Derivation.call (part := input [92,13,10]) (ts := input [36,123]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl (.skip .done)
  exact Derivation.call (part := input [92,13,10]) (ts := input [36,123]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [92]) (ts := input [13,10,36,123]) rfl (crlf c _)) rfl .done

def readLast (c : Config) (ρ : Env) : Read c ρ .TemplateTail last := by
  refine Derivation.call (part := input last.text) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [125]) (ts := input [36,96]) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := input [36]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [96]) (ts := []) rfl .done)
  exact Derivation.call (part := input [36]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.chars (ps := [36]) (ts := input [96]) rfl (.look rfl .done))
    rfl (.skip .done)

def bad (c : Config) (tagged : Bool) : Parse c .TemplateLiteral
    [if tagged then .on .Tagged else .off .Tagged] [invalid] :=
  .call (part := [invalid]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := invalid) (readInvalid c _) .done) rfl .done

theorem malformed (c : Config) :
    templateParts (root (bad c true)) = some [⟨none,lit "\\x"⟩] ∧
    validTemplate (root (bad c true)) = true ∧ validTemplate (root (bad c false)) = false :=
  ⟨rfl,rfl,rfl⟩

def thisExpression : MatchNT .Expression [thisT] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (Checks.PatternAudit.thisRhs (rest := rest) .done) rfl next

def two (args : List Argument) :
    Parse {} .TemplateLiteral args [head,thisT,mid,thisT,last] := by
  refine Derivation.call (part := [head,thisT,mid,thisT,last]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [head,thisT,mid,thisT,last]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := head) (readHead {} _) ?_) rfl .done
  refine thisExpression (rest := [mid,thisT,last]) ?_
  refine Derivation.call (part := [mid,thisT,last]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact Derivation.call (part := [mid,thisT]) (ts := [last]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := mid) (readMid {} _) (thisExpression (rest := [last]) .done))
    rfl (.token (t := last) (readLast {} _) .done)

/-- CRLF before the first interpolation, a line continuation before the
second, and a lone dollar sign before the closing backtick. -/
theorem interpolated (args : List Argument) :
    templateParts (root (two args)) = some [⟨some (lit "\n"),lit "\n"⟩,
      ⟨some JSString.empty,lit "\\\n"⟩,⟨some (lit "$"),lit "$"⟩] ∧
    (templateExpressions (root (two args))).length = 2 := ⟨rfl,rfl⟩

/-- Both wrapper categories formerly included delimiters in TRV. -/
theorem scanner_wrappers (c : Config) :
    (∃ p : Parse c .Template [] (input head.text),
      tv (root p) = some (lit "\n") ∧ trv (root p) = some (lit "\n")) ∧
    (∃ p : Parse c .TemplateSubstitutionTail [] (input mid.text),
      tv (root p) = some JSString.empty ∧ trv (root p) = some (lit "\\\n")) := by
  obtain ⟨p,l⟩ := wrap (kind := .head) (readHead c _)
  obtain ⟨q,r⟩ := wrap (kind := .middle) (readMid c _)
  refine ⟨⟨p,?_⟩,⟨q,?_⟩⟩
  · erw [l]; exact ⟨rfl,rfl⟩
  · erw [r]; exact ⟨rfl,rfl⟩

theorem suffixes (c : Config) (following : Source) :
    Longest c .initial (invalid.text ++ following) invalid.text following ∧
    Longest c .regexp (head.text ++ following) head.text following ∧
    Longest c .regexpOrTail (mid.text ++ following) mid.text following ∧
    Longest c .divOrTail (last.text ++ following) last.text following := by
  exact ⟨(scanner_iff (tail := false) (source := [92,120,96] ++ following) rfl).mpr
      ⟨rfl,.single,rfl,⟨readInvalid c _⟩⟩,
    (scanner_iff (tail := false) (source := [13,10,36,123] ++ following) rfl).mpr
      ⟨rfl,.head,rfl,⟨readHead c _⟩⟩,
    (scanner_iff (tail := true) (source := [92,13,10,36,123] ++ following) rfl).mpr
      ⟨rfl,.middle,rfl,⟨readMid c _⟩⟩,
    (scanner_iff (tail := true) (source := [36,96] ++ following) rfl).mpr
      ⟨rfl,.tail,rfl,⟨readLast c _⟩⟩⟩

end Checks.TemplateLexicalAudit
