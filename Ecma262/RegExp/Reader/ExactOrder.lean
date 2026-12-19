module

public import Ecma262.RegExp.Reader.Forests

@[expose] public section

namespace Ecma262.RegExp.Reader.Forests
open Grammar PatternGrammar PatternGrammar.Priority

/-- Unlike a Boolean search, a failed exhaustive search excludes all
witnesses. An exhausted chart instead reports a separate error. -/
inductive Choice {α : Type} (P : α → Prop) where
  | found (x : α) (ok : P x)
  | absent (no : ¬ ∃ x, P x)

def choose {α : Type} (P : α → Prop) (test : (x : α) → Except Empty (Decidable (P x))) :
    (xs : List α) → Except Empty (Choice (fun x => x ∈ xs ∧ P x))
  | [] => .ok (.absent (by simp))
  | x :: xs => do
    match ← test x with
    | .isTrue yes => return .found x ⟨.head _,yes⟩
    | .isFalse no =>
      match ← choose P test xs with
      | .found y h => return .found y ⟨.tail _ h.1,h.2⟩
      | .absent bad => return .absent (by
          rintro ⟨y,mem,ok⟩
          rcases List.mem_cons.mp mem with rfl|more
          · exact no ok
          · exact bad ⟨y,more,ok⟩)

def chooseAll {α : Type} (xs : All α) (P : α → Prop)
    (test : (x : α) → Except Empty (Decidable (P x))) : Except Empty (Choice P) := do
  match ← choose P test xs.val with
  | .found x ok => return .found x ok.2
  | .absent no => return .absent (fun ⟨x,ok⟩ => no ⟨x,xs.property _,ok⟩)

variable {c : Config} {env : Env} {src rest : Grammar.Stream} {body : List Atom}

abbrev Decide (P : Request → Prop) := (q : Request) → Except Empty (Decidable (P q))

def both {a b : Prop} (x : Except Empty (Decidable a))
    (y : Unit → Except Empty (Decidable b)) : Except Empty (Decidable (a ∧ b)) := do
  match ← x with
  | .isFalse no => return .isFalse (fun h => no h.1)
  | .isTrue yes =>
    match ← y () with
    | .isFalse no => return .isFalse (fun h => no h.2)
    | .isTrue ok => return .isTrue ⟨yes,ok⟩

def checkCall {P : Request → Prop} (recur : Decide P) (c : Config) (q : Request) :
    Except Empty (Decidable (orderedChoice c q.nt → P q)) := do
  if h : orderedChoice c q.nt then
    match ← recur q with
    | .isTrue ok => return .isTrue (fun _ => ok)
    | .isFalse no => return .isFalse (fun ok => no (ok h))
  else return .isTrue (fun ok => (h ok).elim)

def checkTree {P : Request → Prop} (recur : Decide P)
    {env : Env} {src rest : Grammar.Stream} {body : List Atom}
    (d : Chart.D c env body src rest) : Except Empty (Decidable (obeys P d)) :=
  match d with
  | .done => .ok (.isTrue trivial)
  | .chars _ next | .word _ next | .char _ next | .noLT _ next | .look _ next
  | .skip next | .take next => checkTree recur next
  | .call (r := r) (nt := nt) (ρ := ρ) (args := args) (part := part) (ts := suffix)
      _ _ sub _ next =>
    both (checkCall recur c ⟨nt,bindArgs c ρ args,part ++ suffix,r⟩) fun _ =>
      both (checkTree recur sub) fun _ => checkTree recur next
  | .token sub next => both (checkTree recur sub) fun _ => checkTree recur next

/-- For each earlier rule consider *all* endpoints and the recursive
priority of *each* derivation reaching that endpoint. A raw grammar
hit may not be an admissible competitor. -/
def compete {P : Request → Prop} (find : Chart.Lookup c Empty)
    (recur : Decide P) (env : Env) (src : Grammar.Stream) (nt : NT) (r : Rule)
    (member : r ∈ productions c nt) :
    Except Empty (Decidable (contender c P env src r)) := do
  match Chart.Prefix.enabled env r with
  | .isFalse no => return .isFalse (fun h => no h.1)
  | .isTrue enabled =>
    let ends ← (Chart.deriveAll find env r.rhs src)
    let possible := fun rest : Grammar.Stream =>
      r.check.holds c (spelling (src.take (src.length - rest.length))) = true ∧
        ∃ d : Chart.D c env r.rhs src rest, obeys P d
    let found ← choose possible (fun rest => do
      if ok : r.check.holds c (spelling (src.take (src.length - rest.length))) then
        have cert := Chart.LexicalTotal.Rank.bounds (lex := false) (nt := nt) rfl member
        let trees ← enumerate find env r.rhs src rest cert.1 cert.2.2.1
        match ← chooseAll trees (obeys P) (checkTree recur) with
        | .found d valid => return .isTrue ⟨ok,d,valid⟩
        | .absent no => return .isFalse (fun hit => no hit.2)
      else return .isFalse (fun hit => ok hit.1)) ends.val
    match found with
    | .found suffix h => return .isTrue (by
        obtain ⟨mem,check,derive⟩ := h
        obtain ⟨part,eq⟩ := Chart.Body.suffix ends mem
        exact ⟨enabled,part,suffix,eq,by simpa [eq] using check,derive⟩)
    | .absent no => return .isFalse (by
        rintro ⟨_,part,suffix,eq,check,d,ok⟩
        exact no ⟨suffix,(ends.property _).mpr ⟨d⟩,by simp [eq,check],d,ok⟩)

abbrev FirstIn (c : Config) (P : Request → Prop) (q : Request) (rules : List Rule) :=
  ∃ before after, rules = before ++ q.rule :: after ∧
    ∀ prior ∈ before, ¬ contender c P q.env q.source prior

theorem cons_iff {P : Request → Prop} (q : Request) (r : Rule) (rs : List Rule) :
    FirstIn c P q (r :: rs) ↔
      r = q.rule ∨ (¬ contender c P q.env q.source r ∧ FirstIn c P q rs) := by
  constructor
  · rintro ⟨_|⟨head,tail⟩,after,eq,no⟩
    · exact .inl (List.cons.inj eq).1
    · obtain ⟨rfl,rest⟩ := List.cons.inj eq
      exact .inr ⟨no _ (.head _),tail,after,rest,fun x mem => no x (.tail _ mem)⟩
  · rintro (rfl|⟨no,before,after,eq,ok⟩)
    · exact ⟨[],rs,rfl,by simp⟩
    · exact ⟨r::before,after,by rw [eq];rfl,List.forall_mem_cons.mpr ⟨no,ok⟩⟩

def firstIn {P : Request → Prop} (find : Chart.Lookup c Empty)
    (recur : Decide P) (q : Request) :
    (rs : List Rule) → (∀ r ∈ rs, r ∈ productions c q.nt) →
      Except Empty (Decidable (FirstIn c P q rs))
  | [],_ => .ok (.isFalse (by simp [FirstIn]))
  | r :: rs,inside => do
    if eq : r = q.rule then return .isTrue (cons_iff q r rs |>.mpr (.inl eq))
    else
      match ← compete find recur q.env q.source q.nt r (inside _ (.head _)) with
      | .isTrue hit => return .isFalse (fun yes =>
        ((cons_iff q r rs |>.mp yes).resolve_left eq).1 hit)
      | .isFalse no =>
        match ← firstIn find recur q rs (fun _ h => inside _ (.tail _ h)) with
        | .isTrue ok => return .isTrue (cons_iff q r rs |>.mpr (.inr ⟨no,ok⟩))
        | .isFalse bad => return .isFalse (fun yes =>
            bad ((cons_iff q r rs |>.mp yes).resolve_left eq).2)

def checkFirst {P : Request → Prop} (find : Chart.Lookup c Empty)
    (recur : Decide P) (q : Request) :
    Except Empty (Decidable (Priority.first c P q)) := do
  if ok : orderedChoice c q.nt then
    match ← firstIn find recur q (productions c q.nt) (fun _ h => h) with
    | .isTrue yes => return .isTrue (fun _ => yes)
    | .isFalse no => return .isFalse (fun valid => no (valid ok))
  else return .isTrue (fun yes => (ok yes).elim)

/-- The recursion order is the specification model's own well-founded
request rank. `lower` proves higher-ranked requests unobservable here.
The independent height bound covers every underlying derivation. -/
def exactPriority (find : Chart.Lookup c Empty) (q : Request) :
    Except Empty (Decidable (eligible c q)) := do
  let P := fun child : Request => child.rank < q.rank ∧ eligible c child
  let recur : Decide P := fun child => do
    if less : child.rank < q.rank then
      match ← exactPriority find child with
      | .isTrue yes => return .isTrue ⟨less,yes⟩
      | .isFalse no => return .isFalse (fun h => no h.2)
    else return .isFalse (fun h => less h.1)
  let test ← checkFirst find recur q
  return @decidable_of_iff _ _ (by
    rw [eligible_iff]
    exact Priority.lower q (fun _ less => and_iff_right less)) test
termination_by q.rank

def exactOrder (find : Chart.Lookup c Empty)
    (d : Chart.D c env body src rest) : Except Empty (Decidable (recursivelyOrdered d)) :=
  checkTree (exactPriority find) d

end Ecma262.RegExp.Reader.Forests
