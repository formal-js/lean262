import Ecma262.Grammar.Chart
import Ecma262.Grammar.Chart.Prefix.Independence
import Ecma262.Grammar.Chart.Prefix.Decisions
import Std.Data.DHashMap

namespace Checks.ChartSnapshot
open Ecma262 Ecma262.Grammar Chart

/-- Original expansion before normalizing the environment at a cache miss. -/
private def original (c : Config) (q : Query) : List (Action c) :=
  (productions c q.nt).attach.flatMap fun ⟨r,mem⟩ =>
    if active : ∀ pair ∈ r.conditions, q.env pair.1 = pair.2 then
      sequence c q.env r.rhs q.src fun rest d =>
        match accept c q r mem (fun p b h => active (p,b) h) rest d with
        | some ans => [.reply q ans]
        | none => []
    else []

/-- All queued actions, including their answer callbacks and derivations,
are unchanged at every expansion. -/
theorem expansion (c : Config) (q : Query) : Chart.expand c q = original c q := by
  exact congrArg (original c) (Snapshot.query_eq q)

private def earlierStep (c : Config) (table : Std.DHashMap Query (Bucket c))
    (todo : List (Action c)) : Action c → State c
  | .ask q k =>
    match table.get? q with
    | none => ⟨table.insert q {Bucket.empty with waiting := [k]},original c q ++ todo⟩
    | some bucket =>
      ⟨table.insert q {bucket with waiting := k :: bucket.waiting},
        bucket.answers.flatMap k ++ todo⟩
  | .reply q a =>
    let bucket := (table.get? q).getD Bucket.empty
    if bucket.answers.any (fun prev => prev.rest.length == a.rest.length) then
      ⟨table,todo⟩
    else
      ⟨table.insert q (bucket.add a),
        bucket.waiting.flatMap (fun k => k a) ++ todo⟩

private theorem advance_same (c : Config) (table : Std.DHashMap Query (Bucket c))
    (todo : List (Action c)) (a : Action c) :
    advance c table todo a = earlierStep c table todo a := by
  cases a <;> simp only [advance,earlierStep,expansion,Bucket.seen]
  rename_i q k
  cases table.get? q <;> rfl

private def previous (c : Config) : Nat → State c → Except Miss (State c)
  | _, ⟨table,[]⟩ => .ok ⟨table,[]⟩
  | 0, _ => .error .exhausted
  | fuel+1, ⟨table,a::todo⟩ => previous c fuel (earlierStep c table todo a)

/-- No budget, continuation, answer order or final chart can change
at an expansion. This includes a starting table with pending work. -/
theorem unchanged (c : Config) (fuel : Nat) (start : State c) :
    fill c fuel start = previous c fuel start := by
  induction fuel generalizing start with
  | zero => rcases start with ⟨_,_|_⟩ <;> rfl
  | succ fuel ih =>
    rcases start with ⟨_,_|⟨a,as⟩⟩
    · rfl
    · rw [fill,previous,advance_same,ih]

theorem environment (a b : Env) :
    decideEnv a b = @decidable_of_iff _ _ (same a b).symm inferInstance :=
  Subsingleton.elim _ _

open Prefix ASI

variable {c : Config} {ε : Type}

private abbrev originalHash : Hashable Point where
  hash p := hash (flags.map p.env,p.parent,p.body,p.before,p.gap)

/-- Parameterize the previous prefix jump by a provably unchanged
representation of its environment. This compares the returned
neighbor lists, including order and duplicate occurrences. -/
private def representJump (style : Env → Env) (ok : ∀ env, style env = env)
    (find : Lookup c ε) (t : Token) (rest : Stream) (x : Point) :
    Except ε (Choices (Jump c t rest x)) := by
  unfold Jump
  split
  · exact .ok ⟨[_],by intro y; rw [List.mem_singleton,eq_comm]⟩
  · rename_i ρ parent a body want
    by_cases h : permitsGap want true = true
    · exact .ok ⟨[⟨ρ,parent,[a],[],some false⟩],by simp [h,eq_comm]⟩
    · exact .ok ⟨[],by simp [h]⟩
  · rename_i ρ parent nt args body before want
    let env := bindArgs c ρ args
    let P := fun r : Rule =>
      (∀ p b, (p,b) ∈ r.conditions → env p = b) ∧ acceptsPrefix c env r before t rest
    let check : (r : Rule) → Except ε (Decidable (P r)) := fun r => do
      match enabled env r with
      | .isFalse no => return .isFalse (fun h => no h.1)
      | .isTrue yes =>
        match ← accepts find env r before t rest with
        | .isFalse no => return .isFalse (fun h => no h.2)
        | .isTrue accepted => return .isTrue ⟨yes,accepted⟩
    let make := fun r : Rule => Point.mk (style env) (childRole parent nt) r.rhs before want
    exact do
      let rows ← choose P check make (productions c nt)
      return ⟨rows.val,fun y => by rw [rows.property]; simp only [P,make,env,and_assoc,ok]⟩
  · exact .ok ⟨[],by simp⟩

private def originalExpand (seen : Token) (find : Lookup c ε) (t : Token) (rest : Stream) (test : Filter) (x : Point) :
    Except ε (Graph.Expansion (Edge c seen rest) (Hit c t test) x) := do
  let direct ← now find t test x
  let p ← past find seen rest x
  let j ← representJump id (fun _ => rfl) find seen rest x
  return ⟨direct,p.val ++ j.val,fun y => by
    rw [List.mem_append,p.property,j.property,edge_iff]⟩

theorem jumps (find : Lookup c ε) (t : Token) (rest : Stream) (x : Point) :
    jump find t rest x = representJump id (fun _ => rfl) find t rest x := by
  change representJump (fun e => (Snapshot.pack e).read) Snapshot.materialize find t rest x = _
  have eq : (fun e => (Snapshot.pack e).read) = id := funext Snapshot.materialize
  congr 1

/-- Includes observed-token checks, failures returned by the supplied
lookup, every exact path decision and exhaustion at any budget. -/
theorem preserved (seen : Token) (find : Lookup c ε) (t : Token) (rest : Stream)
    (test : Filter) (exhausted : ε) (x : Point) (fuel : Nat) :
    Graph.decidePath (expandWith seen find t rest test) exhausted x fuel =
      @Graph.decidePath _ _ _ _ originalHash _ _
        (originalExpand seen find t rest test) exhausted x fuel := by
  have eq : expandWith seen find t rest test = originalExpand seen find t rest test := by
    funext y
    simp only [expandWith,originalExpand,jumps]
  rw [eq]
  exact Graph.same_decision _ _ _ _ _ _

end Checks.ChartSnapshot
