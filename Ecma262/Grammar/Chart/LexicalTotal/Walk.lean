module

public import Ecma262.Grammar.Chart.LexicalTotal.Rows

@[expose] public section

namespace Ecma262.Grammar.Chart.LexicalTotal

variable {c : Config} {n : Nat} {q : Query} {ρ : Env} {body : List Atom} {src rest : Stream}
  {more : List Atom} {start : Stream}

/-- A syntax constructor prepends a fixed prefix to every successful
suffix witness. It preserves each remaining endpoint. -/
def prepend (tails : List (Hit c ρ body src))
    (f : ∀ {rest}, D c ρ body src rest → D c ρ more start rest) : List (Hit c ρ more start) :=
  tails.map fun x => ⟨x.1,f x.2⟩

theorem prepend_complete {tails : List (Hit c ρ body src)}
    (f : ∀ {rest}, D c ρ body src rest → D c ρ more start rest)
    (found : Seen Sigma.fst tails rest) : Seen Sigma.fst (prepend tails f) rest := by
  obtain ⟨x,h,rfl⟩ := found
  exact ⟨_,List.mem_map.mpr ⟨x,h,rfl⟩,rfl⟩

def chars (before : Walk c n) (ρ : Env) (text : List Nat) (body : List Atom) (src : Stream) :
    StateM (Memo c) (Results c ρ (.chars text :: body) src (n+1)) := do
  let ps := (src.take text.length).flatMap Token.text
  let mid := src.drop text.length
  if h : ps.map Fin.val = text ∧ src = input ps ++ mid then
    let tail ← before ρ body mid
    let add : ∀ {rest}, D c ρ body mid rest → D c ρ (.chars text :: body) src rest :=
      fun {rest} d => Eq.mp (congrArg (fun ts => D c ρ (.chars text :: body) ts rest) h.2.symm)
        (.chars h.1 d)
    return ⟨prepend tail.val add,by
      intro rest d small
      apply prepend_complete
      cases d with
      | @chars _ _ _ suffix _ qs eq next =>
        subst text
        have same : suffix = mid := (Verify.chars_case suffix qs).2.symm
        generalize mid = new at same tail
        subst new
        exact tail.property _ next (Nat.le_of_succ_le_succ small)⟩
  else
    return ⟨[],by
      intro rest d _
      exfalso; apply h
      cases d with
      | @chars _ _ _ suffix _ qs eq next =>
        subst text
        obtain ⟨l,r⟩ := Verify.chars_case suffix qs
        simp [ps,mid,l,r]⟩

def call (before : Walk c n) (ρ : Env) (nt : NT) (args : List Argument)
    (body : List Atom) (src : Stream) :
    StateM (Memo c) (Results c ρ (.call nt args :: body) src (n+1)) := do
  let q : Query := ⟨nt,bindArgs c ρ args,src⟩
  let row ← query before q
  let tails ← gather (β := Hit c ρ (.call nt args :: body) src) Sigma.fst
    (fun a : Reply c q => fun rest =>
      ∃ d : D c ρ body a.rest rest, Rank.height d ≤ n) row.val (fun a _ => do
      let tail ← before ρ body a.rest
      return ⟨prepend tail.val (fun next => a.prepend next),by
        rintro rest ⟨d,h⟩
        exact prepend_complete _ (tail.property _ d h)⟩)
  return ⟨tails.val,by
    intro rest d small
    cases d with
    | @call _ r _ _ part suffix _ _ mem on sub check next =>
      rw [Rank.height,Nat.add_le_add_iff_right,Nat.max_le] at small
      obtain ⟨a,found,eq⟩ := row.property _ mem suffix ⟨on,part,rfl,check,sub,small.1⟩
      apply tails.property _ found
      rw [eq]
      exact ⟨next,small.2⟩⟩

def token (before : Walk c n) (ρ : Env) (nt : NT) (args : List Argument)
    (body : List Atom) (t : Token) (ts : Stream) :
    StateM (Memo c) (Results c ρ (.token nt args :: body) (t::ts) (n+1)) := do
  let inner ← before ρ [.call nt args] (input t.text)
  let branches ← gather (β := Hit c ρ (.token nt args :: body) (t::ts)) Sigma.fst
    (fun x : Hit c ρ [.call nt args] (input t.text) => fun rest =>
      x.1 = [] ∧ ∃ d : D c ρ body ts rest, Rank.height d ≤ n) inner.val fun x _ => do
    if h : x.1 = [] then
      let child : D c ρ [.call nt args] (input t.text) [] :=
        Eq.mp (congrArg (D c ρ [.call nt args] (input t.text)) h) x.2
      let tail ← before ρ body ts
      return ⟨prepend tail.val (fun next => .token child next),by
        rintro rest ⟨_,d,small⟩
        exact prepend_complete _ (tail.property _ d small)⟩
    else return ⟨[],fun _ hit => (h hit.1).elim⟩
  return ⟨branches.val,by
    intro rest d small
    cases d with
    | token sub next =>
      rw [Rank.height,Nat.add_le_add_iff_right,Nat.max_le] at small
      obtain ⟨x,mem,eq⟩ := inner.property _ sub small.1
      exact branches.property _ mem _ ⟨eq,next,small.2⟩⟩

def step (before : Walk c n) (ρ : Env) :
    (body : List Atom) → (ts : Stream) → StateM (Memo c) (Results c ρ body ts (n+1))
  | [], ts => pure ⟨[⟨ts,.done⟩],by intro rest d _;cases d;exact ⟨_,.head _,rfl⟩⟩
  | .call nt args :: more, ts => call before ρ nt args more ts
  | .token nt args :: more, t :: ts => token before ρ nt args more t ts
  | .chars text :: more, ts => chars before ρ text more ts
  | .word text :: more, t :: ts => do
    if h : t.text.map Fin.val = text then
      let tails ← before ρ more ts
      return ⟨prepend tails.val (fun next => .word h next),by
        intro rest d small
        cases d with
        | word _ next => exact prepend_complete _ (tails.property _ next (Nat.le_of_succ_le_succ small))⟩
    else return ⟨[],by intro _ d _;cases d with | word eq _ => contradiction⟩
  | .char k :: more, ⟨[p],false,[]⟩ :: ts => do
    if h : k.accepts p then
      let tails ← before ρ more ts
      return ⟨prepend tails.val (fun next => .char h next),by
        intro rest d small
        cases d with
        | char _ next => exact prepend_complete _ (tails.property _ next (Nat.le_of_succ_le_succ small))⟩
    else return ⟨[],by intro _ d _;cases d with | char eq _ => contradiction⟩
  | .noLT :: more, ts => do
    if h : sameLine ts then
      let tails ← before ρ more ts
      return ⟨prepend tails.val (fun next => .noLT h next),by
        intro rest d small
        cases d with
        | noLT _ next => exact prepend_complete _ (tails.property _ next (Nat.le_of_succ_le_succ small))⟩
    else return ⟨[],by intro _ d _;cases d with | noLT eq _ => contradiction⟩
  | .look b alts :: more, ts => do
    if h : alts.any (fun a => ahead a ts) = b then
      let tails ← before ρ more ts
      return ⟨prepend tails.val (fun next => .look h next),by
        intro rest d small
        cases d with
        | look _ next => exact prepend_complete _ (tails.property _ next (Nat.le_of_succ_le_succ small))⟩
    else return ⟨[],by intro _ d _;cases d with | look eq _ => contradiction⟩
  | .opt a :: more, ts => do
    let skipped ← before ρ more ts
    let taken ← before ρ (a :: more) ts
    return ⟨prepend skipped.val (fun d => .skip d) ++ prepend taken.val (fun d => .take d),by
      intro rest d small
      cases d with
      | skip next =>
        obtain ⟨x,mem,rfl⟩ := skipped.property _ next (Nat.le_of_succ_le_succ small)
        exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨x,mem,rfl⟩),rfl⟩
      | take next =>
        obtain ⟨x,mem,rfl⟩ := taken.property _ next (Nat.le_of_succ_le_succ small)
        exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨x,mem,rfl⟩),rfl⟩⟩
  | .word _ :: _,[] | .token .. :: _,[] | .char _ :: _,[]
  | .char _ :: _,⟨[],_,_⟩ :: _
  | .char _ :: _,⟨_::_::_,_,_⟩ :: _
  | .char _ :: _,⟨[_],true,_⟩ :: _
  | .char _ :: _,⟨[_],false,_::_⟩ :: _ =>
    pure ⟨[],by intro _ d _;cases d⟩

def walk (c : Config) : (n : Nat) → Walk c n
  | 0 => fun _ _ _ => pure ⟨[],fun _ d h => ((Nat.not_le.mpr (Rank.positive d)) h).elim⟩
  | n+1 => step (walk c n)

end Ecma262.Grammar.Chart.LexicalTotal
