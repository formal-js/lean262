module

public import Ecma262.Grammar.Chart.Requests
public import Ecma262.Grammar.ASI

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

/-- Answer a grammar question with evidence either way. Failure to
complete a query is distinct from a proof that the answer is negative. -/
structure PrefixTests (c : Config) (goal : NT) (args : List Argument) (ε : Type) where
  allowed (before : Stream) (t : Token) (rest : Stream) :
    Except ε (Decidable (ASI.allowed c goal args before t rest))
  preserves (before : Stream) (t : Token) :
    Except ε (Decidable (ASI.preserves c goal args before t))
  restricted (before : Stream) (t : Token) (rest : Stream) :
    Except ε (Decidable (ASI.restrictedToken c goal args before t rest))
  atSemi (before rest : Stream) (role : SemicolonRole) :
    Except ε (Decidable (ASI.atToken c goal args before ASI.semi rest role false none))
  whole (ts : Stream) : Except ε (Decidable (Nonempty (Parse c goal args ts)))

namespace Insertion
open ASI

variable {c : Config} {goal : NT} {args : List Argument} {ε : Type}

/-- Either successful branch suffices, even if the other prefix query
was inconclusive. Only two negative witnesses justify a negative answer. -/
private def either {P Q : Prop} (first : Except ε (Decidable P))
    (second : Unit → Except ε (Decidable Q)) : Except ε (Decidable (P ∨ Q)) :=
  match first with
  | .ok (.isTrue yes) => .ok (.isTrue (.inl yes))
  | .ok (.isFalse no) => do
    match ← second () with
    | .isTrue yes => return .isTrue (.inr yes)
    | .isFalse bad => return .isFalse (fun choice => bad (choice.resolve_left no))
  | .error e =>
    match second () with
    | .ok (.isTrue yes) => .ok (.isTrue (.inr yes))
    | _ => .error e

theorem semi_iff :
    (∃ role, atToken c goal args before semi rest role false none ∧
      insertSemicolon role (.restricted true) = true) ↔
    atToken c goal args before semi rest .other false none ∨
    atToken c goal args before semi rest .doWhileEnd false none := by
  constructor
  · rintro ⟨role,hit,permitted⟩
    cases role with
    | other => exact .inl hit
    | doWhileEnd => exact .inr hit
    | _ => cases permitted
  · rintro (h | h)
    · exact ⟨.other,h,rfl⟩
    · exact ⟨.doWhileEnd,h,rfl⟩

def mustInsert (tests : PrefixTests c goal args ε) (before : Stream) (t : Token)
    (rest : Stream) : Except ε (Decidable (mandatory c goal args before t rest)) := do
  if line : t.lineBefore then
    let testSemi := fun _ : Unit =>
      either (tests.atSemi before (t :: rest) .other)
        (fun _ => tests.atSemi before (t :: rest) .doWhileEnd)
    match tests.restricted before t rest with
    | .ok (.isFalse no) => return .isFalse (fun m => no m.2.1)
    | .ok (.isTrue hit) =>
      match ← testSemi () with
      | .isTrue found => return .isTrue ⟨line,hit,semi_iff.mpr found⟩
      | .isFalse no => return .isFalse (fun m => no (semi_iff.mp m.2.2))
    | .error e =>
      match testSemi () with
      | .ok (.isFalse no) => return .isFalse (fun m => no (semi_iff.mp m.2.2))
      | _ => throw e
  else return .isFalse (fun m => line m.1)

private def offending (tests : PrefixTests c goal args ε) (before : Stream) (t : Token)
    (rest : Stream) (role : SemicolonRole) :
    Except ε (Decidable (¬ allowed c goal args before t rest ∧
      insertSemicolon role (.offending t.lineBefore (t.text == [125]) (afterRightParen before)) = true ∧
      preserves c goal args before t)) := do
  if site : insertSemicolon role (.offending t.lineBefore (t.text == [125]) (afterRightParen before)) then
    match ← tests.allowed before t rest with
    | .isTrue hit => return .isFalse (fun p => p.1 hit)
    | .isFalse no =>
      match ← tests.preserves before t with
      | .isTrue keep => return .isTrue ⟨no,site,keep⟩
      | .isFalse impossible => return .isFalse (fun p => impossible p.2.2)
  else return .isFalse (fun p => site p.2.1)

private def restricted (tests : PrefixTests c goal args ε) (before : Stream) (t : Token)
    (rest : Stream) (role : SemicolonRole) :
    Except ε (Decidable (restrictedToken c goal args before t rest ∧
      insertSemicolon role (.restricted t.lineBefore) = true)) := do
  if site : insertSemicolon role (.restricted t.lineBefore) then
    match ← tests.restricted before t rest with
    | .isTrue hit => return .isTrue ⟨hit,site⟩
    | .isFalse no => return .isFalse (fun p => no p.1)
  else return .isFalse (fun p => site p.2)

def beforeToken (tests : PrefixTests c goal args ε) (before : Stream) (t : Token)
    (rest : Stream) (role : SemicolonRole) :
    Except ε (Decidable (BeforeToken c goal args before t rest role)) := do
  match ← either (offending tests before t rest role)
      (fun _ => restricted tests before t rest role) with
  | .isTrue answer => return .isTrue (answer.elim (fun hit => .offending hit.1 hit.2.1 hit.2.2)
      (fun hit => .restricted hit.1 hit.2))
  | .isFalse no => return .isFalse (by
      intro site
      cases site with
      | offending bad ok keep => exact no (.inl ⟨bad,ok,keep⟩)
      | restricted hit ok => exact no (.inr ⟨hit,ok⟩))

private def finish (tests : PrefixTests c goal args ε) (before out : Stream)
    (mask : List Bool) :
    (roles : List SemicolonRole) → Except ε (Decidable (Steps c goal args before [] out mask roles))
  | [] =>
    if aligned : out = [] ∧ mask = [] then
      .ok (.isTrue (by rw [aligned.1,aligned.2]; exact .finish))
    else .ok (.isFalse (by intro steps; cases steps; exact aligned ⟨rfl,rfl⟩))
  | role :: rs => do
    if aligned : out = [semi] ∧ mask = [true] ∧ rs = [] then
      if site : insertSemicolon role (.endOfInput true) then
        match ← tests.whole before with
        | .isFalse no => return .isTrue (by
            rw [aligned.1,aligned.2.1,aligned.2.2]
            exact .eof no site)
        | .isTrue yes => return .isFalse (by
            intro steps
            cases steps with
            | eof no _ => exact no yes)
      else return .isFalse (by intro steps; cases steps; exact site (by assumption))
    else return .isFalse (by intro steps; cases steps; exact aligned ⟨rfl,rfl,rfl⟩)

/-- The accumulated output prefix is stored in reverse order. A copied
token with no preceding line terminator needs no prefix query at all. -/
def check (tests : PrefixTests c goal args ε) (rev : Stream) :
    (src out : Stream) → (mask : List Bool) → (roles : List SemicolonRole) →
    Except ε (Decidable (Steps c goal args rev.reverse src out mask roles))
  | [], out, mask, rs => finish tests rev.reverse out mask rs
  | _::_, [], _, _ | _::_, _, [], _ | _::_, _, _, [] =>
    .ok (.isFalse (by intro steps; cases steps))
  | t::rest, u::out, false::mask, _::rs => do
    if aligned : u = t then
      let needed ← if line : t.lineBefore then mustInsert tests rev.reverse t rest
        else pure (.isFalse (fun m => line m.1))
      match needed with
      | .isTrue must => return .isFalse (by
          intro steps
          cases steps with
          | copy keep _ => exact keep must)
      | .isFalse keep =>
        match ← check tests (t::rev) rest out mask rs with
        | .isTrue next => return .isTrue (by
            rw [aligned]
            exact .copy keep (by simpa only [List.reverse_cons] using next))
        | .isFalse no => return .isFalse (by
            intro steps
            cases steps with
            | copy _ tail => exact no (by simpa only [List.reverse_cons] using tail))
    else return .isFalse (by intro steps; cases steps; exact aligned rfl)
  | _::_, [_], true::_, _ | _::_, _, [true], _ |
    _::_, _, true::true::_, _ | _::_, _, true::_, [_] =>
    .ok (.isFalse (by intro steps; cases steps))
  | t::rest, s::u::out, true::false::mask, role::_::rs => do
    if aligned : s = semi ∧ u = t then
      match ← beforeToken tests rev.reverse t rest role with
      | .isFalse no => return .isFalse (by
          intro steps
          cases steps with
          | insert site _ => exact no site)
      | .isTrue site =>
        match ← check tests (t::semi::rev) rest out mask rs with
        | .isTrue next => return .isTrue (by
            rw [aligned.1,aligned.2]
            exact .insert site (by simpa only [List.reverse_cons,List.append_assoc,
              List.cons_append,List.nil_append] using next))
        | .isFalse no => return .isFalse (by
            intro steps
            cases steps with
            | insert _ tail => exact no (by simpa only [List.reverse_cons,List.append_assoc,
                List.cons_append,List.nil_append] using tail))
    else return .isFalse (by intro steps; cases steps; exact aligned ⟨rfl,rfl⟩)
termination_by structural src _ _ _ => src

end Insertion

/-- Check an insertion mask against this particular derivation's exact
token roles. A negative result rules out only this insertion witness. -/
def insertions (tests : PrefixTests c goal args ε) (original : Stream) (mask : List Bool)
    (d : Parse c goal args tokens) :
    Except ε (Decidable (ASI.Steps c goal args [] original tokens mask (ASI.roles .other d))) :=
  Insertion.check tests [] original tokens mask (ASI.roles .other d)

end Ecma262.Grammar.Chart
