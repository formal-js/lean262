module

public import Ecma262.Grammar.Chart.LexicalTotal.Rank
public import Std.Data.DHashMap.Basic
import Std.Data.DHashMap

@[expose] public section

namespace Ecma262.Grammar.Chart.LexicalTotal

variable {c : Config} {n : Nat} {q : Query} {ρ : Env} {body : List Atom} {src rest : Stream}

/-- A row promises coverage up to a given height. It may also contain
deeper witnesses. This permits reuse of a row already computed with a
larger bound without weakening any witness in it. -/
def Reach (c : Config) (q : Query) (n : Nat) (r : Rule) (rest : Stream) : Prop :=
  (∀ p b, (p,b) ∈ r.conditions → q.env p = b) ∧
  ∃ part, q.src = part ++ rest ∧ r.check.holds c (spelling part) ∧
    ∃ d : D c q.env r.rhs (part ++ rest) rest, Rank.height d ≤ n

def Seen {α : Type} (key : α → Stream) (xs : List α) (rest : Stream) :=
  ∃ x ∈ xs, key x = rest

abbrev Row (c : Config) (q : Query) (n : Nat) :=
  {xs : List (Reply c q) // ∀ r ∈ productions c q.nt, ∀ rest,
    Reach c q n r rest → Seen Reply.rest xs rest}

def Row.weaken (row : Row c q n) (smaller : k ≤ n) : Row c q k :=
  ⟨row.val,by
    rintro r member rest ⟨active,part,eq,yes,d,h⟩
    exact row.property _ member _ ⟨active,part,eq,yes,d,Nat.le_trans h smaller⟩⟩

abbrev Memo (c : Config) := Std.DHashMap Query (fun q => Σ n, Row c q n)
abbrev Hit (c : Config) (ρ : Env) (body : List Atom) (src : Stream) :=
  Σ rest, D c ρ body src rest
abbrev Results (c : Config) (ρ : Env) (body : List Atom) (src : Stream) (n : Nat) :=
  {xs : List (Hit c ρ body src) // ∀ rest, ∀ d : D c ρ body src rest,
    Rank.height d ≤ n → Seen Sigma.fst xs rest}

abbrev Walk (c : Config) (n : Nat) := (ρ : Env) → (body : List Atom) → (ts : Stream) →
  StateM (Memo c) (Results c ρ body ts n)

/-- Combine the certified endpoints of every branch. -/
def gather {α β : Type} (key : β → Stream) (P : α → Stream → Prop) (xs : List α)
    (f : (x : α) → x ∈ xs → StateM (Memo c)
      {ys : List β // ∀ rest, P x rest → Seen key ys rest}) :
    StateM (Memo c) {ys : List β // ∀ x ∈ xs, ∀ rest, P x rest → Seen key ys rest} :=
  match xs with
  | [] => pure ⟨[],by simp⟩
  | x :: more => do
    let here ← f x (.head _)
    let tail ← gather key P more (fun y mem => f y (.tail _ mem))
    return ⟨here.val ++ tail.val,by
      intro y member rest hit
      rcases List.mem_cons.mp member with rfl|next
      · obtain ⟨b,mem,eq⟩ := here.property _ hit
        exact ⟨b,List.mem_append_left _ mem,eq⟩
      · obtain ⟨b,mem,eq⟩ := tail.property _ next _ hit
        exact ⟨b,List.mem_append_right _ mem,eq⟩⟩

/-- Preserve a witness for every endpoint, avoiding multiplication of
equal endpoints across independent grammar choices. -/
def distinct {α : Type} (key : α → Stream) : (xs : List α) →
    {ys : List α // ∀ rest, Seen key xs rest → Seen key ys rest}
  | [] => ⟨[],fun _ h => h⟩
  | x :: xs =>
    let tail := distinct key xs
    if known : tail.val.any (fun y => key y == key x) then
      ⟨tail.val,by
        rintro rest ⟨y,mem,rfl⟩
        rcases List.mem_cons.mp mem with rfl|next
        · obtain ⟨z,h,eq⟩ := List.any_eq_true.mp known
          exact ⟨z,h,eq_of_beq eq⟩
        · exact tail.property _ ⟨_,next,rfl⟩⟩
    else
      ⟨x :: tail.val,by
        rintro rest ⟨y,mem,rfl⟩
        rcases List.mem_cons.mp mem with rfl|next
        · exact ⟨_,.head _,rfl⟩
        · obtain ⟨z,h,eq⟩ := tail.property _ ⟨_,next,rfl⟩
          exact ⟨z,.tail _ h,eq⟩⟩

def rule (walk : Walk c n) (q : Query) (r : Rule) (mem : r ∈ productions c q.nt) :
    StateM (Memo c) {xs : List (Reply c q) // ∀ rest,
      Reach c q n r rest → Seen Reply.rest xs rest} := do
  if ok : ∀ pair ∈ r.conditions, q.env pair.1 = pair.2 then
    let enabled := fun p b h => ok (p,b) h
    let hits ← walk q.env r.rhs q.src
    return ⟨hits.val.filterMap (fun x => accept c q r mem enabled x.1 x.2),by
      rintro rest ⟨_,part,split,checked,d,h⟩
      have dh : ∃ d' : D c q.env r.rhs q.src rest, Rank.height d' ≤ n := by
        rw [split];exact ⟨d,h⟩
      obtain ⟨d',h'⟩ := dh
      obtain ⟨⟨suffix,inner⟩,hit,eq⟩ := hits.property _ d' h'
      change suffix = rest at eq
      subst suffix
      have good : r.check.holds c (spelling (q.src.take (q.src.length - rest.length))) := by
        simpa [split] using checked
      have sat : ∃ a, accept c q r mem enabled rest inner = some a ∧ a.rest = rest := by
        unfold accept
        dsimp only
        rw [← consumed_eq inner] at good
        split
        · exact ⟨_,rfl,rfl⟩
        · rename_i no
          exact (no good).elim
      obtain ⟨a,ha,endEq⟩ := sat
      exact ⟨a,List.mem_filterMap.mpr ⟨⟨rest,inner⟩,hit,ha⟩,endEq⟩⟩
  else
    return ⟨[],by
      rintro rest ⟨enabled,_⟩
      exact False.elim (ok (fun _ h => enabled _ _ h))⟩

def query (walk : Walk c n) (q : Query) : StateM (Memo c) (Row c q n) := do
  if let some ⟨k,row⟩ := (← get).get? q then
    if enough : n ≤ k then return Row.weaken row enough
  let all ← gather Reply.rest (Reach c q n) (productions c q.nt) (rule walk q)
  let reduced := distinct Reply.rest all.val
  let result : Row c q n := ⟨reduced.val,fun r h rest yes =>
    reduced.property rest (all.property r h rest yes)⟩
  modify fun memo => memo.insert q ⟨n,result⟩
  return result

end Ecma262.Grammar.Chart.LexicalTotal
