module

public import Ecma262.Grammar.Chart.Total.Source
public import Ecma262.Grammar.Chart.Prefix.Total
public import Ecma262.Grammar.LexicalDeterminism

@[expose] public section

namespace Ecma262.Grammar.Chart.Total
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {src : Source}

def selectContext (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (fuel : Nat) :
    StableGoal.Oracle c goal args Empty :=
  fun before first src => selectAt syn before first src fun t test =>
    totalAsk c goal args before t [] none test fuel

/-- Keep a witness of the primary grammar and the roles of all actual
insertions. The tree may still require supplemental parsing. -/
structure Primary (c : Config) (goal : NT) (args : List Argument) (src : Source) where
  data : FastContextual c goal args src
  parse : Parse c goal args data.tokens
  steps : Steps c goal args [] data.original data.tokens data.marks (roles .other parse)

def allowed (tests : PrefixTests c goal args Empty)
    (xs : Stream) (ms : List Bool) (d : Parse c goal args ts) :
    Decidable (Steps c goal args [] xs ts ms (roles .other d)) :=
  unexceptional (insertions tests xs ms d)

/-- Parse-failure tests retain all semicolon roles, including roles
which differ between two derivations of the very same tokens. -/
def allRoles (tests : PrefixTests c goal args Empty) (fuel : Nat)
    (xs ts : Stream) (ms : List Bool) :
    Answer (fun d : Parse c goal args ts => Steps c goal args [] xs ts ms (roles .other d)) :=
  let parses := totalParses c goal args ts fuel
  choose _ (fun d e => d = e ∧ Steps c goal args [] xs ts ms (roles .other d))
    (fun d => match allowed tests xs ms d with
      | .isTrue ok => .yes d ⟨rfl,ok⟩
      | .isFalse no => .no fun _ bad => no bad.2)
    parses.val (fun _ _ _ ⟨eq,ok⟩ => eq ▸ ok)
    (fun d ok => ⟨d,parses.property d,rfl,ok⟩)

def primaryAt (tests : PrefixTests c goal args Empty) (fuel : Nat)
    (xs ts : Stream) (ms : List Bool) :
    Answer (fun d : Parse c goal args ts => Steps c goal args [] xs ts ms (roles .other d)) :=
  match totalParse c goal args ts fuel with
  | ⟨none,empty⟩ => .no fun d _ => Bool.noConfusion (empty.mpr ⟨d⟩)
  | ⟨some d,_⟩ =>
    match allowed tests xs ms d with
    | .isTrue ok => .yes d ok
    | .isFalse _ => allRoles tests fuel xs ts ms

def primaryCandidate (tests : PrefixTests c goal args Empty) (fuel : Nat)
    (data : FastContextual c goal args src) :
    Except Empty (Option (Primary c goal args src)) :=
  match primaryAt tests fuel data.original data.tokens data.marks with
  | .yes d steps => .ok (some ⟨data,d,steps⟩)
  | .no _ => .ok none

theorem primaryMiss (find : Lookup c Empty) (oracle : StableGoal.Oracle c goal args Empty)
    (syn : LexicalAudit.syntactic goal = true) (tests : PrefixTests c goal args Empty)
    (fuel : Nat)
    (miss : searchContextualFast find oracle src (primaryCandidate tests fuel)
      .guided (rejectOracle syn tests) = .ok none) :
    ParseFailure c goal args src := by
  apply ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,d,steps,_⟩⟩⟩
  obtain ⟨data,orig,mask,declined⟩ :=
    Failure.searched (find := find) (oracle := oracle) (tests := tests) (syn := syn)
      Failure.unrestricted lex steps (Failure.full_paths syn d) 0 (primaryCandidate tests fuel) miss
  have aligned := data.aligned
  rw [orig,mask] at aligned
  have eq := aligned.unique (Augmented.of_steps steps)
  unfold primaryCandidate at declined
  split at declined
  · cases declined
  · rename_i no _
    rw [orig,mask,eq] at no
    exact no d steps

def primary (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat := 200000) :
    Except (PLift (ParseFailure c goal args src)) (Primary c goal args src) :=
  let find := totalLookup c fuel
  let oracle := selectContext c goal args syn fuel
  let tests := totalTests c goal args fuel
  match h : searchContextualFast find oracle src (primaryCandidate tests fuel)
      .guided (rejectOracle syn tests) with
  | .ok (some p) => .ok p
  | .ok none => .error ⟨primaryMiss find oracle syn tests fuel h⟩
  | .error err => nomatch err

end Ecma262.Grammar.Chart.Total
