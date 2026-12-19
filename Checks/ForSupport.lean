import Ecma262.Runtime.StatementAudit.ForLoops
import Checks.ForOfAudit

namespace Checks.ForSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Runtime.StatementAudit Runtime.StatementAudit.ForLoops Runtime.ScriptSyntax SourceCode
open Checks.ClassSyntax (className)
open Checks.PatternAudit (rhs)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

example (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ForStatement ∨ k = .ForInOfStatement)
    (ready : ForLoops.Ready r opts n y s k) :
    Local r opts (config r (base r) n) y s := local_of_ready ok req kind ready

/-- The accepted shape replaces the original LHS with an assignment
pattern. There is no expression result required at that address. -/
example :
    (Checks.PatternAudit.replaceArray (root Checks.PatternAudit.loop)).children.map position =
      (ForOfAudit.slots .values .assignment).map some := by rfl

example :
    (root Checks.ForOfAudit.asyncResource).children.map position =
      (ForOfAudit.slots .asyncValues .lexical).map some := by rfl

example :
    (root Checks.LoopAudit.localFor).children.map position =
      (LoopAudit.forSlots .lexical true true).map some := by rfl

example : isAnnex (root Checks.StatementErrors.initialized).children = true := by rfl

theorem keysReady (r : Realm) (path : List Nat) :
    ForLoops.Each r {} {} false (root Checks.ForOfAudit.keys).children path 0 := by
  intro i nt t e ns h
  obtain ⟨less,_⟩ := List.getElem?_eq_some_iff.mp h
  have hi : i < 8 := less
  match i with
  | 0 | 1 | 2 | 4 | 6 => cases h
  | 3 =>
    cases h
    exact ⟨.name className,rfl,.varName rfl⟩
  | 5 =>
    cases h
    exact ⟨.expr rhs,rfl,.expr⟩
  | 7 =>
    cases h
    exact ⟨.body {code := .empty},rfl,.body rfl⟩
  | _ + 8 => omega

theorem keysSupported (r : Realm) (path : List Nat) :
    Supported r {} {} (root Checks.ForOfAudit.keys) path := by
  apply standard (mode := .keys) (form := .variable)
  · rfl
  · exact ⟨rfl,rfl,rfl⟩
  · exact keysReady r path

theorem annexReady (r : Realm) (path : List Nat) :
    ForLoops.Each r {} Checks.StatementErrors.legacy true
      (root Checks.StatementErrors.initialized).children path 0 := by
  intro i nt t e ns h
  obtain ⟨less,_⟩ := List.getElem?_eq_some_iff.mp h
  have hi : i < 9 := less
  match i with
  | 0 | 1 | 2 | 5 | 7 => cases h
  | 3 =>
    cases h
    exact ⟨.name Checks.StatementErrors.name,rfl,.id rfl⟩
  | 4 =>
    cases h
    exact ⟨.expr rhs,rfl,.init⟩
  | 6 =>
    cases h
    exact ⟨.expr rhs,rfl,.expr⟩
  | 8 =>
    cases h
    exact ⟨.body {code := .empty},rfl,.body rfl⟩
  | _ + 9 => omega

theorem annexSupported (r : Realm) (path : List Nat) :
    Supported r {} Checks.StatementErrors.legacy (root Checks.StatementErrors.initialized) path := by
  apply initializedLoop
  · rfl
  · exact ⟨rfl,rfl,rfl⟩
  · exact annexReady r path


private theorem raw (d : Parse c nt [] ts) (off : nt ≠ .ReturnStatement) : Raw c (root d) := by
  cases d with
  | call m enabled sub check done =>
    cases done
    simp only [root,List.append_nil]
    exact .licensed ⟨_,m,enabled,check,sub,rfl⟩ off rfl

private def resolved := Checks.PatternAudit.replaceArray (root Checks.PatternAudit.loop)

theorem patternReady (r : Realm) (path : List Nat) :
    ForLoops.Each r {} {} false resolved.children path 0 := by
  intro i nt t e ns h
  obtain ⟨less,_⟩ := List.getElem?_eq_some_iff.mp h
  have hi : i < 7 := less
  match i with
  | 0 | 1 | 3 | 5 => cases h
  | 2 =>
    cases h
    exact ⟨.pattern (.assignment Checks.PatternAudit.emptyPattern),rfl,.assign⟩
  | 4 =>
    cases h
    exact ⟨.expr rhs,rfl,.rhs⟩
  | 6 =>
    cases h
    exact ⟨.body {code := .empty},rfl,.body rfl⟩
  | _ + 7 => omega

theorem patternSupported (r : Realm) (path : List Nat) :
    Supported r {} {} resolved path := by
  apply supportEnumeration (c := {})
  · exact ⟨_,_,[],raw Checks.PatternAudit.loop (by decide),
      Checks.PatternAudit.loop_refinement.refines,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact patternReady r path

private def headerBody : ScriptBody :=
  {code := .lexical false none [.identifier className none],
   lexical := [⟨className,false⟩],blockScope := some [.lexical [className] false]}

theorem classicReady (r : Realm) (path : List Nat) :
    ForLoops.Each r {} {} false (root Checks.LoopAudit.localFor).children path 0 := by
  intro i nt t e ns h
  obtain ⟨less,_⟩ := List.getElem?_eq_some_iff.mp h
  have hi : i < 8 := less
  match i with
  | 0 | 1 | 4 | 6 => cases h
  | 2 =>
    cases h
    exact ⟨.body headerBody,rfl,.lexical rfl⟩
  | 3 =>
    cases h
    exact ⟨.expr {code := .literal (.boolean false)},rfl,.expr⟩
  | 5 =>
    cases h
    exact ⟨.expr rhs,rfl,.expr⟩
  | 7 =>
    cases h
    exact ⟨.body {code := .empty},rfl,.body rfl⟩
  | _ + 8 => omega

theorem classicSupported (r : Realm) (path : List Nat) :
    Supported r {} {} (root Checks.LoopAudit.localFor) path := by
  apply supportClassic (c := {})
  · exact ⟨_,_,[],raw Checks.LoopAudit.localFor (by decide),.unchanged,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact classicReady r path

end Checks.ForSupport
