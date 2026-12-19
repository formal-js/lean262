module

public import Ecma262.Runtime.IdentifierReference
public import Ecma262.Runtime.LiteralObjects.Names

@[expose] public section

namespace Ecma262.Runtime.IdentifierReference
open Grammar Syntax

variable {c : Config} {t : Token} {δ : Dispatch} {h h' : Heap} {s : JSString} {units : Units}
  {r : Realm}

theorem primary (r : Realm) (c : Config) (legacy strict tail : Bool) (us : Units) :
    production r c legacy .PrimaryExpression [.expression (identifierExpr strict us)] tail =
    .ok (.expression (identifierExpr strict us)) := rfl

theorem grouped (r : Realm) (c : Config) (legacy strict tail : Bool) (us : Units) :
    production r c legacy .ParenthesizedExpression
      [.word [40],.expression (identifierExpr strict us),.word [41]] tail =
    .ok (.expression {identifierExpr strict us with isIdentifierRef := false}) := rfl

theorem grouped_strict_delete (us : Units) :
    prefixExpr {strict := true} .UnaryExpression [100,101,108,101,116,101]
      {identifierExpr true us with isIdentifierRef := false} = .error .syntaxError := by
  unfold identifierExpr
  split <;> rfl

theorem object_stops (r : Realm) (obj : ObjectId) (name : OversizedName)
    (rest : List LiteralDefinition) (json : Bool) {out : Outcome Unit} :
    ¬ Runs δ h (LiteralObjects.propertyDefinitionEvaluation r obj
      (.oversizedShorthand name :: rest) json) h' out :=
  LiteralObjects.Names.no_missing

theorem reference (strict : Bool) (fits : fromUnits units = some s) (ref : Reference) :
    Runs δ h ((identifierExpr strict units).eval r) h' (.ok (.ref ref)) ↔
      Runs δ h (resolveBinding s strict) h' (.ok ref) := by
  rw [available strict fits]
  change Runs δ h (Program.bind (resolveBinding s strict)
      (fun r => Program.done (Operand.ref r))) h' (.ok (Operand.ref ref)) ↔ _
  rw [Conventions.question_iff]
  constructor
  · rintro (⟨_,_,read,last⟩|⟨_,_,eq⟩)
    · cases last
      exact read
    · contradiction
  · exact fun run => Or.inl ⟨_,_,run,.done⟩

theorem normal_is_reference {operand : Operand} (strict : Bool)
    (run : Runs δ h ((identifierExpr strict units).eval r) h' (.ok operand)) :
    ∃ ref, operand = .ref ref := by
  obtain ⟨_,_,_,_,result,_,_,_,eq⟩ := (resolved strict).mp run
  cases result <;> cases eq
  exact ⟨_,rfl⟩

def yieldParse (c : Config) (word : t.text = [121,105,101,108,100]) :
    Parse c .IdentifierReference [] [t] :=
  .call (part := [t]) (ts := []) (r := ⟨[(.Yield,false)],_,.always⟩)
    (.tail _ (.head _)) (by simp [bindArgs]) (.word (by rw [word]; rfl) .done) rfl .done

def awaitParse (c : Config) (word : t.text = [97,119,97,105,116]) :
    Parse c .IdentifierReference [] [t] :=
  .call (part := [t]) (ts := []) (r := ⟨[(.Await,false)],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp [bindArgs]) (.word (by rw [word]; rfl) .done) rfl .done

theorem yield_translation (c : Config) (r : Realm) (legacy : Bool)
    (word : t.text = [121,105,101,108,100]) :
    translate r c legacy (root (yieldParse c word)) =
      if c.strict then .error .syntaxError
      else .ok (.expression (identifierExpr c.strict [121,105,101,108,100])) := by
  cases t
  cases word
  cases c with
  | mk _ m strict _ _ _ => cases m <;> cases strict <;> rfl

theorem await_translation (c : Config) (r : Realm) (legacy : Bool)
    (word : t.text = [97,119,97,105,116]) :
    translate r c legacy (root (awaitParse c word)) =
      if c.moduleGoal then .error .syntaxError
      else .ok (.expression (identifierExpr c.strict [97,119,97,105,116])) := by
  cases t
  cases word
  cases c with
  | mk _ m strict _ _ _ => cases m <;> cases strict <;> rfl

end Ecma262.Runtime.IdentifierReference
