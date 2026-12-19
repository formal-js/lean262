module

public import Ecma262.Grammar.Chart.Snapshot

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

deriving instance DecidableEq for Token
deriving instance Hashable for Token
deriving instance Hashable for NT

def flags : List Param :=
  [.Await,.Default,.Extended,.In,.NamedCaptureGroups,.Pattern,.Return,.Sep,.Tagged,
   .UnicodeMode,.UnicodeSetsMode,.Using,.Yield]

theorem listed (p : Param) : p ∈ flags := by cases p <;> decide

theorem same (a b : Env) : a = b ↔ flags.map a = flags.map b := by
  constructor
  · rintro rfl; rfl
  · intro h
    funext p
    exact List.map_inj_left.mp h _ (listed p)

/-- Compare the parameter values directly, avoiding two intermediate lists. -/
def equalFlags (a b : Env) : Bool :=
  a .Await == b .Await &&
  a .Default == b .Default &&
  a .Extended == b .Extended &&
  a .In == b .In &&
  a .NamedCaptureGroups == b .NamedCaptureGroups &&
  a .Pattern == b .Pattern &&
  a .Return == b .Return &&
  a .Sep == b .Sep &&
  a .Tagged == b .Tagged &&
  a .UnicodeMode == b .UnicodeMode &&
  a .UnicodeSetsMode == b .UnicodeSetsMode &&
  a .Using == b .Using &&
  a .Yield == b .Yield

theorem equalFlags_iff (a b : Env) : equalFlags a b = true ↔ a = b := by
  rw [same]
  simp [flags,equalFlags,and_assoc]

/-- A shared environment is equal by reflexivity. Otherwise compare
all the parameter values, without constructing intermediate lists. -/
def decideEnv (a b : Env) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    decidable_of_iff _ (equalFlags_iff a b)

local instance : DecidableEq Env := decideEnv

/-- The original list hash exactly, specialized to the finite flag list. -/
def hashFlags (env : Env) : UInt64 :=
  let h := mixHash 7 (hash (env .Await))
  let h := mixHash h (hash (env .Default))
  let h := mixHash h (hash (env .Extended))
  let h := mixHash h (hash (env .In))
  let h := mixHash h (hash (env .NamedCaptureGroups))
  let h := mixHash h (hash (env .Pattern))
  let h := mixHash h (hash (env .Return))
  let h := mixHash h (hash (env .Sep))
  let h := mixHash h (hash (env .Tagged))
  let h := mixHash h (hash (env .UnicodeMode))
  let h := mixHash h (hash (env .UnicodeSetsMode))
  let h := mixHash h (hash (env .Using))
  let h := mixHash h (hash (env .Yield))
  h

theorem hashFlags_eq (env : Env) : hashFlags env = hash (flags.map env) := by rfl

/-- Shared suffixes are frequent when requests start at the same
position. The kernel still decides equality structurally. -/
local instance : DecidableEq Stream :=
  fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b
    (fun _ => inferInstanceAs (Decidable (a = b)))

/-- Each key includes the exact suffix, including trivia and line
terminator information. Parameters are the values after argument binding. -/
structure Query where
  nt : NT
  env : Env
  src : Stream
  deriving DecidableEq

/-- Include the distinguishing digits of escaped names and of common
numeric literals while bounding the cost for unbounded token lengths. -/
private def sampleText : Nat → Source → UInt64 → UInt64
  | 0, _, h | _, [], h => h
  | n+1, p :: ps, h => sampleText n ps (mixHash h (hash p.val))

/-- A bounded fingerprint for dispatch into buckets. Equality continues
to compare the entire stream including trivia and line terminators. -/
private def stamp : Nat → Stream → UInt64 → UInt64
  | 0, _, h | _, [], h => h
  | n+1, t :: ts, h => stamp n ts (mixHash h (sampleText 12 t.text 7))

instance : Hashable Query where
  hash q := stamp 9 q.src (mixHash (hash q.nt) (hashFlags q.env))

def Snapshot.query (q : Query) : Query := {q with env := (Snapshot.pack q.env).read}

theorem Snapshot.query_eq (q : Query) : Snapshot.query q = q := by
  simp [Snapshot.query,Snapshot.materialize]

structure Reply (c : Config) (q : Query) where
  part : Stream
  rest : Stream
  split : q.src = part ++ rest
  rule : Rule
  member : rule ∈ productions c q.nt
  enabled : ∀ p b, (p,b) ∈ rule.conditions → q.env p = b
  sub : Derivation c (productions c) q.env rule.rhs (part ++ rest) rest
  checked : rule.check.holds c (spelling part)

abbrev D (c : Config) := Derivation c (productions c)

def Reply.prepend {rest : Stream} {body : List Atom} {ρ : Env} {nt : NT} {args : List Argument} {ts : Stream}
    (a : Reply c ⟨nt,bindArgs c ρ args,ts⟩) (after : D c ρ body a.rest rest) :
    D c ρ (.call nt args :: body) ts rest :=
  Eq.mp (congrArg (fun start => D c ρ (.call nt args :: body) start rest) a.split.symm)
    (.call a.member a.enabled a.sub a.checked after)

def Reply.complete {ρ : Env} {nt : NT} {args : List Argument} {ts : Stream}
    (a : Reply c ⟨nt,bindArgs c ρ args,ts⟩) (done : a.rest = []) :
    D c ρ [.call nt args] ts [] :=
  a.prepend (Eq.mp (congrArg (fun t => D c ρ [] t []) done.symm) Derivation.done)

/-- Only the direct children of a rule need to be inspected. Each call
already carries its exact consumed prefix. Lexical subtrees below a token
do not count as extra syntactic positions. -/
def consumed (d : Derivation c g env atoms src rest) : Nat :=
  match d with
  | .done => 0
  | .chars (ps := ps) _ tail => ps.length + consumed tail
  | .word _ tail | .char _ tail | .token _ tail => consumed tail + 1
  | .look _ tail | .noLT _ tail | .skip tail | .take tail => consumed tail
  | .call (part := part) _ _ _ _ tail => part.length + consumed tail

theorem consumed_length (d : Derivation c g env atoms src rest) :
    src.length = consumed d + rest.length := by
  induction d <;>
    simp only [consumed,input,List.length_append,List.length_cons,List.length_map] <;> omega

theorem consumed_eq (d : Derivation c g env atoms src rest) :
    consumed d = src.length - rest.length := by rw [consumed_length d,Nat.add_sub_cancel]

/-- A wrapper production with a single consuming child can reuse the
child's entire prefix, even in the presence of zero-width conditions. -/
private def singlePart (d : Derivation c g env atoms src rest) : Option Stream :=
  match d with
  | .call (part := part) _ _ _ _ tail => if consumed tail = 0 then some part else none
  | .look _ tail | .noLT _ tail | .skip tail | .take tail => singlePart tail
  | _ => none

private theorem singlePart_eq (d : Derivation c g env atoms src rest)
    (found : singlePart d = some xs) : xs = src.take (consumed d) := by
  induction d <;> simp only [singlePart,consumed] at found ⊢
  all_goals try first | contradiction | solve_by_elim
  split at found
  · rename_i h
    cases found
    simp [h]
  · contradiction

private def matched (d : Derivation c g env atoms src rest) : Stream :=
  match singlePart d with
  | some part => part
  | none => src.take (consumed d)

private theorem matched_eq (d : Derivation c g env atoms src rest) :
    matched d = src.take (consumed d) := by
  unfold matched
  split
  · exact singlePart_eq d ‹_›
  · rfl

/-- Avoid spelling arbitrarily long spans for unconditional productions. -/
private def checkPart (c : Config) (part : Stream) : Condition → Bool
  | .always => true
  | cond => cond.holds c (spelling part)

private theorem checkPart_eq (c : Config) (part : Stream) (cond : Condition) :
    checkPart c part cond = cond.holds c (spelling part) := by cases cond <;> rfl

private def spanOf (d : Derivation c g env atoms src rest) : Stream :=
  src.take (consumed d)

private def validPart (c : Config) (part : Stream) (cond : Condition) : Bool :=
  cond.holds c (spelling part)

@[csimp] theorem span_shared : @spanOf = @matched := by
  funext c g env atoms src rest d
  exact (matched_eq d).symm

@[csimp] theorem valid_shared : validPart = checkPart := by
  funext c part cond
  exact (checkPart_eq c part cond).symm

def accept (c : Config) (q : Query) (r : Rule) (mem : r ∈ productions c q.nt)
    (ok : ∀ p b, (p,b) ∈ r.conditions → q.env p = b)
    (rest : Stream) (d : D c q.env r.rhs q.src rest) : Option (Reply c q) :=
  let part := spanOf d
  have split : q.src = part ++ rest := by
    obtain ⟨xs,h⟩ := d.suffix
    simp [part,spanOf,consumed_eq,h]
  if valid : validPart c part r.check then
    some ⟨part,rest,split,r,mem,ok,split ▸ d,valid⟩
  else none

/-- Calls subscribe to a query. A new answer wakes the continuations
that were waiting for it, including those from a left-recursive rule. -/
inductive Action (c : Config) where
  | ask (q : Query) (k : Reply c q → List (Action c))
  | reply (q : Query) (a : Reply c q)

end Ecma262.Grammar.Chart
