module

public import Ecma262.Grammar.Chart.Expand
public import Std.Data.DHashMap.Basic
import Std.Data.DHashMap
public import Std.Data.HashSet.Basic
import Std.Data.HashSet

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart

structure Bucket (c : Config) (q : Query) where
  answers : List (Reply c q)
  waiting : List (Reply c q → List (Action c)) := []

  sizes : Std.HashSet Nat
  indexed : ∀ n, n ∈ sizes ↔ ∃ a ∈ answers, a.part.length = n

def Bucket.empty : Bucket c q := ⟨[],[],{},by simp⟩

def Bucket.add (b : Bucket c q) (a : Reply c q) : Bucket c q where
  answers := a :: b.answers
  waiting := b.waiting
  sizes := b.sizes.insert a.part.length
  indexed n := by
    simp only [Std.HashSet.mem_insert,b.indexed,List.mem_cons,beq_iff_eq]
    constructor
    · rintro (rfl | ⟨x,mem,eq⟩)
      · exact ⟨_,.inl rfl,rfl⟩
      · exact ⟨_,.inr mem,eq⟩
    · rintro ⟨x,rfl | mem,eq⟩
      · exact .inl eq
      · exact .inr ⟨_,mem,eq⟩

/-- The index makes exactly the original endpoint comparison.
Alternative parses are kept in the same order as before. -/
private theorem same_endpoint (a b : Reply c q) :
    a.part.length = b.part.length ↔ a.rest.length = b.rest.length := by
  have h₁ := congrArg List.length a.split
  have h₂ := congrArg List.length b.split
  simp only [List.length_append] at h₁ h₂
  omega

theorem Bucket.seen (b : Bucket c q) (a : Reply c q) :
    b.sizes.contains a.part.length =
      b.answers.any (fun prev => prev.rest.length == a.rest.length) := by
  apply Bool.eq_iff_iff.mpr
  simp [b.indexed,same_endpoint]

structure State (c : Config) where
  table : Std.DHashMap Query (Bucket c) := {}
  pending : List (Action c) := []

/-- This search targets existence of a derivation. Alternative trees with
the same nonterminal, parameters and endpoints are interchangeable for
the parent grammar test. They need not be interchangeable for early
errors, supplemental parsing or evaluation. -/
def advance (c : Config) (table : Std.DHashMap Query (Bucket c))
    (todo : List (Action c)) : Action c → State c
  | .ask q k =>
    match table.get? q with
    | none => ⟨table.insert q {Bucket.empty with waiting := [k]},expand c q ++ todo⟩
    | some bucket =>
      ⟨table.insert q {bucket with waiting := k :: bucket.waiting},
        bucket.answers.flatMap k ++ todo⟩
  | .reply q a =>
    let bucket := (table.get? q).getD Bucket.empty
    if bucket.sizes.contains a.part.length then
      ⟨table,todo⟩
    else
      ⟨table.insert q (bucket.add a),
        bucket.waiting.flatMap (fun k => k a) ++ todo⟩

inductive Miss where
  | exhausted
  | noWitness
  deriving Repr

def fill (c : Config) : Nat → State c → Except Miss (State c)
  | _, ⟨table,[]⟩ => .ok ⟨table,[]⟩
  | 0, _ => .error .exhausted
  | fuel+1, ⟨table,a::todo⟩ => fill c fuel (advance c table todo a)

def answers (c : Config) (q : Query) (fuel : Nat) : Except Miss (List (Reply c q)) := do
  let chart ← fill c fuel {pending := [.ask q (fun _ => [])]}
  return ((chart.table.get? q).getD Bucket.empty).answers

def firstComplete {ρ : Env} {nt : NT} {args : List Argument} {ts : Stream} :
    List (Reply c ⟨nt,bindArgs c ρ args,ts⟩) → Except Miss (D c ρ [.call nt args] ts [])
  | [] => .error .noWitness
  | a :: more => if done : a.rest = [] then .ok (a.complete done) else firstComplete more

/-- A successful result is a derivation in the generated grammar,
including all lexical children. No negative result of this function
is used to infer a SyntaxError. -/
def parse (c : Config) (nt : NT) (args : List Argument) (ts : Stream) (fuel : Nat) :
    Except Miss (Parse c nt args ts) := do
  let replies ← answers c ⟨nt,bindArgs c (fun _ => false) args,ts⟩ fuel
  firstComplete replies

end Ecma262.Grammar.Chart
