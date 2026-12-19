module

public import Ecma262.Grammar.Chart.Failure.Search
public import Ecma262.Grammar.Chart.Failure.Roles
public import Ecma262.Grammar.Chart.Source

@[expose] public section

namespace Ecma262.Grammar.Chart
open ASI

namespace Failure
variable {c : Config} {goal : NT} {args : List Argument} {ε : Type}
  {before original tokens : Stream} {mask : List Bool} {src : Source}
  {find : Lookup c ε} {oracle : StableGoal.Oracle c goal args ε}
  {tests : PrefixTests c goal args ε} {check : RoleOracle c goal args ε}
  {syn : LexicalAudit.syntactic goal = true}

/-- The do-while terminator permits every site available to any
semicolon role. A necessary test may therefore check all roles at once.
It cannot establish that a particular parse uses these roles. -/
theorem permissive (ok : insertSemicolon role site = true) :
    insertSemicolon .doWhileEnd site = true := by
  cases role <;> cases site <;> simp_all [insertSemicolon]
  all_goals first | exact Or.inl (by assumption) | grind

theorem forget_roles (steps : Steps c goal args before original tokens mask rs) :
    Steps c goal args before original tokens mask (List.replicate mask.length .doWhileEnd) := by
  induction steps with
  | finish => exact .finish
  | eof no site => exact .eof no (permissive site)
  | copy keep _ ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .copy keep ih
  | insert site _ ih =>
    simp only [List.length_cons,List.replicate_succ]
    refine .insert ?_ ih
    cases site with
    | offending bad ok keep => exact .offending bad (permissive ok) keep
    | restricted hit ok => exact .restricted hit (permissive ok)

/-- The augmented stream must be derivable, and the insertion mask
must work for some role assignment. Each inserted semicolon must
have a grammar path with a permitted role. The paths may come from
different derivations, so passing these tests alone cannot prove success. -/
def Viable (c : Config) (goal : NT) (args : List Argument)
    (original : Stream) (mask : List Bool) : Prop :=
  Nonempty (Parse c goal args (ParseFailure.replay original mask)) ∧
    Screen c goal args [] (ParseFailure.replay original mask) mask ∧
    ∃ rs, Steps c goal args [] original (ParseFailure.replay original mask) mask rs

theorem viable (syn : LexicalAudit.syntactic goal = true) (d : Parse c goal args tokens)
    (steps : Steps c goal args [] original tokens mask (roles .other d)) :
    Viable c goal args original mask := by
  unfold Viable
  rw [ParseFailure.replay_steps steps]
  exact ⟨⟨d⟩,screen_of_steps steps (full_paths syn d),_,steps⟩

theorem blocked (syn : LexicalAudit.syntactic goal = true) (no : ¬Viable c goal args original mask) :
    ParseFailure.Blocked c goal args original mask :=
  fun d steps => no (viable syn d steps)

def leaf (tests : PrefixTests c goal args ε) (check : RoleOracle c goal args ε)
    (original : Stream) (mask : List Bool) :
    Except ε (Decidable (Viable c goal args original mask)) := do
  let tokens := ParseFailure.replay original mask
  match ← tests.whole tokens with
  | .isFalse no => return .isFalse (fun yes => no yes.1)
  | .isTrue parse =>
    match ← Insertion.check tests [] original tokens mask
        (List.replicate mask.length .doWhileEnd) with
    | .isTrue steps =>
      match ← checkRoles check [] tokens mask with
      | .isTrue legal => return .isTrue ⟨parse,legal,_,steps⟩
      | .isFalse no => return .isFalse (fun yes => no yes.2.1)
    | .isFalse no => return .isFalse (by
        rintro ⟨_,_,_,steps⟩
        exact no (forget_roles steps))

abbrev Candidate (c : Config) (goal : NT) (args : List Argument) (src : Source) :=
  {data : FastContextual c goal args src // Viable c goal args data.original data.marks}

def candidate (tests : PrefixTests c goal args ε) (check : RoleOracle c goal args ε)
    (data : FastContextual c goal args src) :
    Except ε (Option (Candidate c goal args src)) := do
  match ← leaf tests check data.original data.marks with
  | .isFalse _ => return none
  | .isTrue possible => return some ⟨data,possible⟩

theorem leaf_miss {data : FastContextual c goal args src}
    (declined : candidate tests check data = .ok none) : ¬ Viable c goal args data.original data.marks := by
  unfold candidate at declined
  cases eq : leaf tests check data.original data.marks with
  | error => simp [eq,Bind.bind,Except.bind] at declined
  | ok answer =>
    cases answer with
    | isTrue => simp [eq,Bind.bind,Except.bind,pure,Except.pure] at declined
    | isFalse no => exact no

def seek (find : Lookup c ε) (oracle : StableGoal.Oracle c goal args ε)
    (syn : LexicalAudit.syntactic goal = true) (tests : PrefixTests c goal args ε)
    (check : RoleOracle c goal args ε) (src : Source) : Except ε (Option (Candidate c goal args src)) :=
  searchContextualFast find oracle src (candidate tests check) .guided (rejectOracle syn tests)

/-- Every hypothetical primary parse fixes a lexical path including
leading trivia, rescans and a possible final insertion. Exhaustion of
all viable paths refutes that parse independently of the parse chosen
by any positive chart search. -/
theorem certified (miss : seek find oracle syn tests check src = .ok none) :
    ParseFailure c goal args src := by
  apply ParseFailure.iff_no_tree.mpr
  rintro ⟨_,⟨⟨lex,d,steps,_⟩⟩⟩
  obtain ⟨data,orig,mask,declined⟩ :=
    searched (find := find) (oracle := oracle) (tests := tests) (syn := syn)
      unrestricted lex steps (full_paths syn d) 0 (candidate tests check) miss
  have no := leaf_miss declined
  rw [orig,mask] at no
  exact no (viable syn d steps)

end Failure

/-- A successful certificate refutes every primary parse. An inner
none leaves rejection undecided, including the case where every
surviving candidate requires a closer look at actual semicolon roles.
The outer error reports an unfinished or unverified chart query. -/
def rejectSource (c : Config) (goal : NT) (args : List Argument)
    (syn : LexicalAudit.syntactic goal = true) (src : Source) (fuel : Nat) :
    Except CheckFailure (Option (PLift (ParseFailure c goal args src))) :=
  match checked : Failure.seek (lookup c fuel) (selectContext c goal args syn fuel)
      syn (tests c goal args fuel) (Failure.roleTests c goal args fuel) src with
  | .error e => .error e
  | .ok (some _) => .ok none
  | .ok none => .ok (some ⟨Failure.certified checked⟩)

def rejectScript (c : Config) (src : Source) (fuel : Nat) :=
  rejectSource c .Script [] (by decide) src fuel

end Ecma262.Grammar.Chart
