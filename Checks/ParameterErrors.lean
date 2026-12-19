import Checks.ASI
import Ecma262.Grammar.Generators
import Ecma262.Runtime.Script

namespace Checks.ParameterErrors
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.ScriptSyntax

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def x : Token := {text := [120]}
def comma : Token := {text := [44]}
def left : Token := {text := [123]}
def right : Token := {text := [125]}
def dots : Token := {text := [46,46,46]}

abbrev MatchNT (nt : NT) (tokens : Stream) :=
  ∀ {ρ args rest out body}, Derivation {} (productions {}) ρ body rest out →
    Derivation {} (productions {}) ρ (.call nt args :: body) (tokens ++ rest) out

def bindingX : MatchNT .BindingIdentifier [x] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := x) ?_ .done) rfl .done
  exact Checks.ASI.SourceCheck.letter 120 rfl .done

def paramX : MatchNT .FormalParameter [x] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2
    refine Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact bindingX (.skip .done)

def emptyPattern : MatchNT .FormalParameter [left,right] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  exact Derivation.call (part := [left,right]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := left) rfl (.word (t := right) rfl .done)) rfl .done

def firstX : MatchNT .FormalParameterList [x] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [x]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (paramX .done) rfl next

def appendParam {xs ys : Stream} (before : MatchNT .FormalParameterList xs)
    (after : MatchNT .FormalParameter ys) : MatchNT .FormalParameterList (xs ++ comma :: ys) := by
  intro ρ args rest out body next
  refine Derivation.call (part := xs ++ comma :: ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  rw [List.append_assoc]
  exact before (.word (t := comma) rfl (after .done))

def duplicate : MatchNT .FormalParameterList [x,comma,x] := appendParam firstX paramX
def patterns : MatchNT .FormalParameterList [x,comma,x,comma,left,right] := appendParam duplicate emptyPattern

def simple : Parse {} .FormalParameters [] [x,comma,x] := by
  exact Derivation.call (part := [x,comma,x]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (duplicate .done) rfl .done

def plain : Parse {} .FormalParameters [] [x,comma,x,comma,left,right] := by
  exact Derivation.call (part := [x,comma,x,comma,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (patterns .done) rfl .done

def trailing : Parse {} .FormalParameters [] [x,comma,x,comma,left,right,comma] := by
  exact Derivation.call (part := [x,comma,x,comma,left,right,comma]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (patterns (.word (t := comma) rfl .done)) rfl .done

def rest : Parse {} .FormalParameters [] [x,comma,dots,x] := by
  refine Derivation.call (part := [x,comma,dots,x]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by simp)
    (firstX (.word (t := comma) rfl ?_)) rfl .done
  iterate 2
    refine Derivation.call (part := [dots,x]) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .word (t := dots) rfl (bindingX .done)

def method : Parse {} .UniqueFormalParameters [] [x,comma,x,comma,left,right,comma] := by
  refine Derivation.call (part := [x,comma,x,comma,left,right,comma]) (ts := [])
    (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  exact Derivation.call (part := [x,comma,x,comma,left,right,comma]) (ts := [])
    (r := ⟨[],_,.always⟩) (.tail _ (.tail _ (.tail _ (.head _)))) (by simp)
    (patterns (.word (t := comma) rfl .done)) rfl .done

def check (r : Realm) (strict : Bool) (tree : Node) : Syntax.Translation (List JSString × Bool) :=
  match translateBody r {strict} {} tree with
  | .error e => .error e
  | .ok (.params ps) => .ok (parameterNames ps,simpleParameters ps)
  | _ => .error (.unsupported tree.symbol)

variable (r : Realm)

theorem simple_list :
    GeneratorDefinition.requiresUniqueParameters false (root simple) = false ∧
    check r false (root simple) = .ok ([lit "x",lit "x"],true) ∧
    check r true (root simple) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

/-- The non-normative note after §15.1.1 is broader than the production
to which its second early error attaches. The same non-simple parameter
list has the same BoundNames and simplicity with or without the comma. -/
theorem trailing_comma :
    GeneratorDefinition.requiresUniqueParameters false (root plain) = true ∧
    GeneratorDefinition.requiresUniqueParameters false (root trailing) = false ∧
    boundNames (root plain) = .ok [lit "x",lit "x"] ∧
    boundNames (root trailing) = .ok [lit "x",lit "x"] ∧
    GeneratorDefinition.simple (root plain) = false ∧
    GeneratorDefinition.simple (root trailing) = false ∧
    check r false (root plain) = .error .syntaxError ∧
    check r false (root trailing) = .ok ([lit "x",lit "x"],false) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rest_alternative :
    GeneratorDefinition.requiresUniqueParameters false (root rest) = false ∧
    check r false (root rest) = .ok ([lit "x",lit "x"],false) ∧
    check r true (root rest) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

theorem unique_or_strict :
    GeneratorDefinition.requiresUniqueParameters false (root method) = true ∧
    check r false (root method) = .error .syntaxError ∧
    check r true (root trailing) = .error .syntaxError := ⟨rfl,rfl,rfl⟩

theorem strict_names (ps : List Parameter) (unique trailingComma : Bool) :
    validParameterNames true unique ps trailingComma = decide (parameterNames ps).Nodup := by
  simp [validParameterNames,requiresUniqueParameterNames]

theorem unique_names (ps : List Parameter) (strict trailingComma : Bool) :
    validParameterNames strict true ps trailingComma = decide (parameterNames ps).Nodup := by
  simp [validParameterNames,requiresUniqueParameterNames]

theorem non_simple_plain (ps : List Parameter) (present : ps.isEmpty = false)
    (noRest : ps.any Parameter.isRest = false) (nonSimple : simpleParameters ps = false) :
    validParameterNames false false ps false = decide (parameterNames ps).Nodup := by
  simp [validParameterNames,requiresUniqueParameterNames,present,noRest,nonSimple]

theorem comma_or_rest (ps : List Parameter) (trailingComma : Bool)
    (alternative : trailingComma = true ∨ ps.any Parameter.isRest = true) :
    validParameterNames false false ps trailingComma = true := by
  rcases alternative with h | h <;> simp [validParameterNames,requiresUniqueParameterNames,h]

end Checks.ParameterErrors
