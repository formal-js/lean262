module

public import Ecma262.Runtime.Runner.Realm
public import Ecma262.Runtime.ParseScript

@[expose] public section

namespace Ecma262.Runtime.Runner

/-- The host pipeline keeps ParseScript's list of syntax errors distinct
from both thrown values and search failure. -/
def script (r : Realm) (text : SourceText) (host : Option Nat := none)
    (options : ScriptSyntax.Options := {}) : Program (ParseResult Completion) := do
  match ← parseScript r text host options with
  | .error errors => return .error errors
  | .ok id => return .ok (← evaluateScriptRecord id options)

/-- Attach syntactic evidence without changing the heap or any part of the
execution derivation so far. -/
def withParses {rel : Heap → Outcome α → Prop} (init : Search rel) (es : List Entry) :
    Search rel := do
  let a ← init
  return {a with next := {a.next with parses := es ++ a.next.parses, parseIndex := a.next.parseIndex.prepend es}}

def runScript (policies : RealmLayout.Policies) (text : SourceText) (es : List Entry)
    (fuel : Nat) (hooks : RealmHooks := {}) :=
  follow (withParses (initializeRealm policies fuel hooks) es) fuel
    (fun _ => script (RealmLayout.realm policies) text)
    (ecmaFrames (RealmLayout.realm policies) {agentSignifier := policies.agentSignifier} {} (some StableSort.policy))

/-- Extract a particular normal completion from a search. -/
def normal {rel : Heap → Outcome α → Prop} (search : Search rel) : Option α :=
  match search with
  | .ok ⟨_,.ok x,_,_⟩ => some x
  | _ => none

theorem normal_sound {rel : Heap → Outcome α → Prop} {search : Search rel}
    (success : normal search = some value) : ∃ h, rel h (.ok value) := by
  cases search with
  | error => contradiction
  | ok a =>
    obtain ⟨h,out,s,proof⟩ := a
    cases out with
    | error => contradiction
    | ok x =>
      cases success
      exact ⟨h,proof⟩

theorem script_sound {policies : RealmLayout.Policies} {text : SourceText} {es : List Entry}
    {fuel : Nat} {hooks : RealmHooks} {result : ParseResult Completion}
    (success : normal (runScript policies text es fuel hooks) = some result) :
    let r := RealmLayout.realm policies
    ∃ h, Runs (ecmaDispatch r {} {agentSignifier := policies.agentSignifier} (some StableSort.policy)) empty
      (do initializeHostDefinedRealm r hooks; script r text) h (.ok result) :=
  normal_sound success

end Ecma262.Runtime.Runner
