module

public import Ecma262.Grammar.Chart.LexicalTotal

@[expose] public section

namespace Ecma262.Grammar.Chart
namespace AllParses
open LexicalTotal

/- The ordinary chart merges replies with equal endpoints. This is
sound for recognition, but a competing derivation can have a different
capture count, a different static error or different priority decisions.
Here we use that chart only to prune impossible endpoints, and keep
every individual derivation between the remaining endpoints. -/

abbrev Cover (α : Type) (P : α → Prop) :=
  {xs : List α // ∀ a, P a → a ∈ xs}

abbrev All (α : Type) := {xs : List α // ∀ x, x ∈ xs}

def batches {α β ε : Type} (P : α → β → Prop) (xs : List α)
    (f : (x : α) → x ∈ xs → Except ε (Cover β (P x))) :
    Except ε (Cover β (fun b => ∃ x ∈ xs, P x b)) :=
  match xs with
  | [] => .ok ⟨[],by simp⟩
  | x :: more => do
    let here ← f x (.head _)
    let later ← batches P more (fun y mem => f y (.tail _ mem))
    return ⟨here.val ++ later.val,by
      rintro b ⟨y,mem,hit⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact List.mem_append_left _ (here.property _ hit)
      · exact List.mem_append_right _ (later.property _ ⟨_,rest,hit⟩)⟩

def pair {α β γ : Type} (xs : All α) (ys : All β) (f : α → β → γ) :=
  xs.val.flatMap fun x => ys.val.map (f x)

theorem mem_pair (xs : All α) (ys : All β) (f : α → β → γ) (x : α) (y : β) :
    f x y ∈ pair xs ys f :=
  List.mem_flatMap.mpr ⟨x,xs.property x,List.mem_map.mpr ⟨y,ys.property y,rfl⟩⟩

variable {c : Config} {env : Env} {src rest mid part : Grammar.Stream}
  {body : List Atom} {nt : NT} {args : List Argument} {r : Rule}

abbrev Enough (c : Config) (env : Env) (body : List Atom) (src rest : Grammar.Stream) (n : Nat) :=
  ∀ d : D c env body src rest, Rank.height d ≤ n

abbrev Requests (c : Config) (ε : Type) (n : Nat) := (env : Env) → (body : List Atom) →
  (src rest : Grammar.Stream) → Enough c env body src rest n → Except ε (All (D c env body src rest))

abbrev Call (c : Config) (env : Env) (nt : NT) (args : List Argument)
    (body : List Atom) (src rest : Grammar.Stream) :=
  D c env (.call nt args :: body) src rest

def key (d : Call c env nt args body src rest) : Grammar.Stream × Rule :=
  match d with
  | .call (r := rule) (ts := suffix) .. => (suffix,rule)

def prepend (eq : src = part ++ mid) (member : r ∈ productions c nt)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b)
    (checked : r.check.holds c (spelling part))
    (sub : D c (bindArgs c env args) r.rhs (part ++ mid) mid)
    (tail : D c env body mid rest) : Call c env nt args body src rest :=
  Eq.mp (congrArg (fun ts => Call c env nt args body ts rest) eq.symm)
    (.call member enabled sub checked tail)

theorem decompose (eq : src = part ++ mid)
    (d : Call c env nt args body src rest) (same : key d = (mid,r)) :
    ∃ member enabled checked sub tail, d = prepend (r := r) eq member enabled checked sub tail := by
  cases d with
  | @call _ _ _ _ before after _ _ member enabled sub checked tail =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have := List.append_cancel_right eq
    subst before
    exact ⟨member,enabled,checked,sub,tail,rfl⟩

def alternatives (recur : Requests c ε n) (env : Env) (nt : NT) (args : List Argument)
    (body : List Atom) (src rest mid part : Grammar.Stream) (eq : src = part ++ mid)
    (limit : Enough c env (.call nt args :: body) src rest (n+1))
    (yes : Derives c env body mid rest)
    (tail : All (D c env body mid rest)) (r : Rule) (mem : r ∈ productions c nt) :
    Except ε (Cover (Call c env nt args body src rest) (fun d => key d = (mid,r))) := do
  match Chart.Prefix.enabled (bindArgs c env args) r with
  | .isFalse no => return ⟨[],by
      intro d hit
      obtain ⟨_,enabled,_⟩ := decompose eq d hit
      exact False.elim (no enabled)⟩
  | .isTrue enabled =>
    if checked : r.check.holds c (spelling part) then
      let sub ← recur (bindArgs c env args) r.rhs (part ++ mid) mid (by
        subst src
        obtain ⟨after⟩ := yes
        intro inner
        have h := limit (.call mem enabled inner checked after)
        rw [Rank.height] at h
        omega)
      return ⟨pair sub tail (prepend eq mem enabled checked),by
        intro d hit
        obtain ⟨_,_,_,inner,after,rfl⟩ := decompose eq d hit
        exact mem_pair sub tail (prepend eq mem enabled checked) inner after⟩
    else
      return ⟨[],by
        intro d hit
        obtain ⟨_,_,ok,_⟩ := decompose eq d hit
        exact False.elim (checked ok)⟩

/-- Prune a split before descending the left-recursive call. For example,
the final Term in Alternative must have a derivation of its own. -/
def calls (find : Chart.Lookup c ε) (recur : Requests c ε n)
    (env : Env) (nt : NT) (args : List Argument) (body : List Atom)
    (src rest : Grammar.Stream) (limit : Enough c env (.call nt args :: body) src rest (n+1)) :
    Except ε (All (Call c env nt args body src rest)) := do
  let mids ← (Chart.deriveAll find env [.call nt args] src)
  let all ← batches (fun mid (d : Call c env nt args body src rest) => (key d).1 = mid)
      mids.val fun mid h => do
    let part := src.take (src.length - mid.length)
    have eq : src = part ++ mid := by
      obtain ⟨xs,split⟩ := Chart.Body.suffix mids h
      simp [part,split]
    match ← (Chart.derive find env body mid rest) with
    | .isFalse no => return ⟨[],by
        intro d hit
        obtain ⟨_,_,_,_,tail,_⟩ := decompose (r := (key d).2) eq d (by rw [← hit])
        exact False.elim (no ⟨tail⟩)⟩
    | .isTrue yes =>
      let tail ← recur env body mid rest (by
        obtain ⟨d⟩ := (mids.property _).mp h
        cases d with
        | call mem on inner check done =>
          cases done
          intro after
          have h := limit (.call mem on inner check after)
          rw [Rank.height] at h
          omega)
      let choices ← batches (fun r (d : Call c env nt args body src rest) => key d = (mid,r))
        (productions c nt) (alternatives recur env nt args body src rest mid part eq limit yes tail)
      return ⟨choices.val,by
        intro d hit
        have eqKey : key d = (mid,(key d).2) := by rw [← hit]
        obtain ⟨mem,_⟩ := decompose eq d eqKey
        exact choices.property d ⟨_,mem,eqKey⟩⟩
  return ⟨all.val,by
    intro d
    apply all.property
    refine ⟨(key d).1,?_,rfl⟩
    apply (mids.property _).mpr
    cases d with
    | call mem enabled sub checked _ => exact ⟨.call mem enabled sub checked .done⟩⟩

theorem charsLimit {word : List Nat} {ps : Source}
    (limit : Enough c env (.chars word :: body) src rest (n+1))
    (eq : ps.map Fin.val = word ∧ src = input ps ++ mid) : Enough c env body mid rest n := by
  rcases eq with ⟨rfl,rfl⟩
  intro d
  exact Nat.le_of_succ_le_succ (limit (.chars rfl d))

def chars (recur : Requests c ε n) (env : Env) (word : List Nat) (body : List Atom)
    (src rest : Grammar.Stream) (present : Derives c env (.chars word :: body) src rest) :
    (limit : Enough c env (.chars word :: body) src rest (n+1)) →
    Except ε (All (D c env (.chars word :: body) src rest)) := fun limit => do
  let ps := (src.take word.length).flatMap Token.text
  let mid := src.drop word.length
  have eqs : ps.map Fin.val = word ∧ src = input ps ++ mid := by
    obtain ⟨d⟩ := present
    cases d with
    | @chars _ _ _ suffix _ qs eq next =>
      subst word
      obtain ⟨left,right⟩ := Chart.Verify.chars_case suffix qs
      simp [ps,mid,left,right]
  let tails ← recur env body mid rest (charsLimit limit eqs)
  let add := fun tail : D c env body mid rest =>
    Eq.mp (congrArg (fun ts => D c env (.chars word :: body) ts rest) eqs.2.symm)
      (Derivation.chars eqs.1 tail)
  return ⟨tails.val.map add,by
    intro d
    apply List.mem_map.mpr
    cases d with
    | @chars _ _ _ suffix _ qs eq next =>
      subst word
      have same : qs = ps := (Chart.Verify.chars_case suffix qs).1.symm
      have endEq : suffix = mid := (Chart.Verify.chars_case suffix qs).2.symm
      generalize ps = pts at eqs same add
      generalize mid = rest' at eqs endEq add tails
      subst pts rest'
      exact ⟨next,tails.property _,rfl⟩⟩

def step (find : Chart.Lookup c ε) (recur : Requests c ε n)
    (env : Env) (rest : Grammar.Stream) :
    (body : List Atom) → (src : Grammar.Stream) → Derives c env body src rest →
      Enough c env body src rest (n+1) →
      Except ε (All (D c env body src rest))
  | [],src,ok,_ => do
    have eq : src = rest := by obtain ⟨d⟩ := ok; cases d; rfl
    return ⟨[eq ▸ .done],by intro d; cases d; exact .head _⟩
  | .call nt args :: body,src,_,limit => calls find recur env nt args body src rest limit
  | .chars word :: body,src,ok,limit => chars recur env word body src rest ok limit
  | .word word :: body,t :: more,ok,limit => do
    have hit : t.text.map Fin.val = word := by
      obtain ⟨d⟩ := ok; cases d with | word hit _ => exact hit
    let tails ← recur env body more rest
      (fun d => Nat.le_of_succ_le_succ (limit (.word hit d)))
    return ⟨tails.val.map (Derivation.word hit),by
      intro d; cases d with
      | word _ next => exact List.mem_map.mpr ⟨_,tails.property next,rfl⟩⟩
  | .char k :: body,⟨[p],false,[]⟩ :: more,ok,limit => do
    have hit : k.accepts p := by
      obtain ⟨d⟩ := ok; cases d with | char hit _ => exact hit
    let tails ← recur env body more rest
      (fun d => Nat.le_of_succ_le_succ (limit (.char hit d)))
    return ⟨tails.val.map (Derivation.char hit),by
      intro d; cases d with
      | char _ next => exact List.mem_map.mpr ⟨_,tails.property next,rfl⟩⟩
  | .noLT :: body,src,ok,limit => do
    have hit : sameLine src := by
      obtain ⟨d⟩ := ok; cases d with | noLT hit _ => exact hit
    let tails ← recur env body src rest
      (fun d => Nat.le_of_succ_le_succ (limit (.noLT hit d)))
    return ⟨tails.val.map (Derivation.noLT hit),by
      intro d; cases d with
      | noLT _ next => exact List.mem_map.mpr ⟨_,tails.property next,rfl⟩⟩
  | .look b alts :: body,src,ok,limit => do
    have hit : alts.any (fun a => ahead a src) = b := by
      obtain ⟨d⟩ := ok; cases d with | look hit _ => exact hit
    let tails ← recur env body src rest
      (fun d => Nat.le_of_succ_le_succ (limit (.look hit d)))
    return ⟨tails.val.map (Derivation.look hit),by
      intro d; cases d with
      | look _ next => exact List.mem_map.mpr ⟨_,tails.property next,rfl⟩⟩
  | .opt a :: body,src,_,limit => do
    let skip ← recur env body src rest (fun d => Nat.le_of_succ_le_succ (limit (.skip d)))
    let take ← recur env (a::body) src rest (fun d => Nat.le_of_succ_le_succ (limit (.take d)))
    return ⟨skip.val.map Derivation.skip ++ take.val.map Derivation.take,by
      intro d; cases d with
      | skip next => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,skip.property next,rfl⟩)
      | take next => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,take.property next,rfl⟩)⟩
  | .token nt args :: body,t :: more,ok,limit => do
    let child ← recur env [.call nt args] (input t.text) [] (by
      obtain ⟨d⟩ := ok
      cases d with
      | token _ next =>
        intro sub
        have h := limit (.token sub next)
        rw [Rank.height] at h
        omega)
    let tails ← recur env body more rest (by
      obtain ⟨d⟩ := ok
      cases d with
      | token sub _ =>
        intro next
        have h := limit (.token sub next)
        rw [Rank.height] at h
        omega)
    return ⟨pair child tails Derivation.token,by
      intro d; cases d with
      | token sub next => exact mem_pair child tails Derivation.token sub next⟩
  | .word _ :: _,[],ok,_ | .token .. :: _,[],ok,_ =>
    False.elim (by obtain ⟨d⟩ := ok; cases d)
  | .char _ :: _,[],ok,_
  | .char _ :: _,⟨[],_,_⟩ :: _,ok,_
  | .char _ :: _,⟨_::_::_,_,_⟩ :: _,ok,_
  | .char _ :: _,⟨[_],true,_⟩ :: _,ok,_
  | .char _ :: _,⟨[_],false,_::_⟩ :: _,ok,_ =>
    False.elim (by obtain ⟨d⟩ := ok; cases d)

/-- The zero case is reachable only for a request with no derivation.
The parent passes a proof of the height bound at every recursive call. -/
def descend (find : Chart.Lookup c ε) : (n : Nat) → Requests c ε n
  | 0 => fun _ _ _ _ limit => .ok ⟨[],fun d => False.elim ((Nat.not_le.mpr (Rank.positive d)) (limit d))⟩
  | n+1 => fun ρ body src rest limit => do
    match ← Chart.derive find ρ body src rest with
    | .isFalse no => return ⟨[],fun d => False.elim (no ⟨d⟩)⟩
    | .isTrue yes => step find (descend find n) ρ rest body src yes limit

def enumerate (find : Chart.Lookup c ε) (env : Env) (body : List Atom)
    (src rest : Grammar.Stream) (safe : body.all (Rank.allowed false))
    (small : Rank.width body ≤ 14) : Except ε (All (D c env body src rest)) :=
  descend find (40 * (Rank.size false src - Rank.size false rest) + Rank.credit body + 1) env body src rest
    (fun d => Rank.bounded d safe small)

end AllParses

def totalForests (c : Config) (ρ : Env) (body : List Atom) (ts rest : Stream)
    (safe : body.all (LexicalTotal.Rank.allowed false))
    (small : LexicalTotal.Rank.width body ≤ 14) (fastFuel : Nat := 200000) :
    {ds : List (D c ρ body ts rest) // ∀ d, d ∈ ds} :=
  unexceptional (AllParses.enumerate (totalLookup c fastFuel) ρ body ts rest safe small)

/-- Complete primary derivations at a fixed endpoint. Results are not
deduplicated by their span, so observers may inspect arbitrary choices
in the interior of each derivation. No uniqueness is asserted. -/
def totalParses (c : Config) (nt : NT) (args : List Argument) (ts : Stream)
    (fastFuel : Nat := 200000) :
    {ds : List (Parse c nt args ts) // ∀ d, d ∈ ds} :=
  let chart := totalCache c ⟨nt,bindArgs c (fun _ => false) args,ts⟩ fastFuel
  unexceptional (AllParses.enumerate chart.find (fun _ => false) [.call nt args] ts [] rfl
    (by change 1 ≤ 14; decide))

end Ecma262.Grammar.Chart
