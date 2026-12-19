module

public import Ecma262.RegExp.Reader.Widen

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader
open Grammar PatternGrammar

variable {c : Config} {env : Env} {src mid part rest : Stream}
  {body : List Atom} {a : Atom} {r : Rule} {nt : NT} {args : List Argument}
  {forest head : List Node}

/-- Every full derivation between these endpoints has the same syntax
tree. The test below is structural, not an assumption that ECMAScript's
grammar is unambiguous. -/
def Rigid (c : Config) (env : Env) (body : List Atom) (src rest : Stream)
    (forest : List Node) : Prop :=
  ∀ d : Chart.D c env body src rest, d.forest = forest

def ForcedMid (c : Config) (env : Env) (a : Atom) (body : List Atom)
    (src rest mid : Stream) : Prop :=
  ∀ t, Derives c env [a] src t → Derives c env body t rest → t = mid

def ForcedRule (c : Config) (env : Env) (nt : NT) (part mid : Stream) (r : Rule) : Prop :=
  ∀ alt ∈ productions c nt, (∀ p b, (p,b) ∈ alt.conditions → env p = b) →
    alt.check.holds c (spelling part) = true →
      Derives c env alt.rhs (part ++ mid) mid → alt = r

private def each {α : Type} (P : α → Prop) (test : (x : α) → Except Failure (PLift (P x))) :
    (xs : List α) → Except Failure (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let one ← test x
    let others ← each P test xs
    return ⟨List.forall_mem_cons.mpr ⟨one.down,others.down⟩⟩

private def impossible (find : Chart.Lookup c Chart.CheckFailure) (env : Env)
    (body : List Atom) (src rest : Stream) :
    Except Failure (PLift (¬ Derives c env body src rest)) := do
  match ← (Chart.derive find env body src rest).mapError Failure.chart with
  | .isTrue _ => throw .uncertifiedEarlyError
  | .isFalse no => return ⟨no⟩

/-- A rival split only matters if the suffix of the same RHS also
reaches the queried end. This admits alternatives with many legal
prefixes, including a left-recursive sequence of terms. -/
def forceMid (find : Chart.Lookup c Chart.CheckFailure) (env : Env) (a : Atom)
    (body : List Atom) (src rest mid : Stream) :
    Except Failure (PLift (ForcedMid c env a body src rest mid)) := do
  let ends ← (Chart.deriveAll find env [a] src).mapError Failure.chart
  let all ← each (fun t => Derives c env body t rest → t = mid) (fun t => do
    if eq : t = mid then return ⟨fun _ => eq⟩
    else
      let no ← impossible find env body t rest
      return ⟨fun yes => False.elim (no.down yes)⟩) ends.val
  return ⟨fun t ok => all.down t ((ends.property _).mpr ok)⟩

def forceRule (find : Chart.Lookup c Chart.CheckFailure) (env : Env) (nt : NT)
    (part mid : Stream) (r : Rule) :
    Except Failure (PLift (ForcedRule c env nt part mid r)) :=
  each (fun alt : Rule => (∀ p b, (p,b) ∈ alt.conditions → env p = b) →
      alt.check.holds c (spelling part) = true →
        Derives c env alt.rhs (part ++ mid) mid → alt = r)
    (fun alt => do
      if eq : alt = r then return ⟨fun _ _ _ => eq⟩
      match Chart.Prefix.enabled env alt with
      | .isFalse no => return ⟨fun yes => False.elim (no yes)⟩
      | .isTrue _ =>
        if ok : alt.check.holds c (spelling part) then
          let no ← impossible find env alt.rhs (part ++ mid) mid
          return ⟨fun _ _ yes => False.elim (no.down yes)⟩
        else return ⟨fun _ yes => False.elim (ok yes)⟩)
    (productions c nt)

theorem Rigid.chars (eq : ps.map Fin.val = text)
    (unique : Rigid c env body mid rest forest) :
    Rigid c env (.chars text :: body) (input ps ++ mid) rest (.terminal (input ps) :: forest) := by
  generalize split : input ps ++ mid = ts
  intro alt
  cases alt with
  | @chars _ _ _ more _ qs eq' next =>
    have same : ps = qs := by
      apply List.ext_getElem
      · have lengths := congrArg List.length (eq.trans eq'.symm)
        simpa using lengths
      · intro i h k
        apply Fin.ext
        have points := eq.trans eq'.symm
        exact (List.getElem_map ..).symm.trans ((List.getElem_of_eq points (by simpa using h)).trans
          (List.getElem_map ..))
    subst qs
    have common := List.append_cancel_left split
    subst more
    exact congrArg (List.cons _) (unique next)

theorem Rigid.call
    (split : ForcedMid c env (.call nt args) body (part ++ mid) rest mid)
    (rule : ForcedRule c (bindArgs c env args) nt part mid r)
    (sub : Rigid c (bindArgs c env args) r.rhs (part ++ mid) mid head)
    (tail : Rigid c env body mid rest forest) :
    Rigid c env (.call nt args :: body) (part ++ mid) rest
      (.production nt part (bindArgs c env args) head :: forest) := by
  generalize eq : part ++ mid = ts at split sub ⊢
  intro alt
  cases alt with
  | @call _ other _ _ before after _ _ mem enabled inner checked next =>
    have same := split after ⟨.call mem enabled inner checked .done⟩ ⟨next⟩
    subst after
    have start := List.append_cancel_right eq
    subst before
    have chosen := rule other mem enabled checked ⟨inner⟩
    subst other
    simp only [Derivation.forest,sub inner,tail next]

theorem Rigid.skip (only : ¬ Derives c env (a :: body) src rest)
    (tail : Rigid c env body src rest forest) :
    Rigid c env (.opt a :: body) src rest forest := by
  intro d
  cases d with
  | skip next => exact tail next
  | take next => exact False.elim (only ⟨next⟩)

theorem Rigid.take (only : ¬ Derives c env body src rest)
    (whole : Rigid c env (a :: body) src rest forest) :
    Rigid c env (.opt a :: body) src rest forest := by
  intro d
  cases d with
  | skip next => exact False.elim (only ⟨next⟩)
  | take next => exact whole next

/-- Certify that every path producing these endpoints has the same
forest. In particular this proof uses actual grammar alternatives, not
the order in which the chart happened to discover replies. -/
def rigid (find : Chart.Lookup c Chart.CheckFailure)
    {env : Env} {body : List Atom} {src rest : Stream} (d : Chart.D c env body src rest) :
    Except Failure (PLift (Rigid c env body src rest d.forest)) :=
  match d with
  | .done => .ok ⟨by intro other; cases other; rfl⟩
  | .chars h next => do
    let tail ← rigid find next
    return ⟨Rigid.chars h tail.down⟩
  | .word _ next => do
    let tail ← rigid find next
    return ⟨by
      intro other
      cases other with
      | word _ k => exact congrArg (List.cons _) (tail.down k)⟩
  | .char _ next => do
    let tail ← rigid find next
    return ⟨by
      intro other
      cases other with
      | char _ k => exact congrArg (List.cons _) (tail.down k)⟩
  | .noLT _ next => do
    let tail ← rigid find next
    return ⟨by intro other; cases other with | noLT _ k => exact tail.down k⟩
  | .look _ next => do
    let tail ← rigid find next
    return ⟨by intro other; cases other with | look _ k => exact tail.down k⟩
  | .skip (a := a) (body := body) (ts := ts) next => do
    let excluded ← impossible find env (a :: body) ts rest
    let tail ← rigid find next
    return ⟨Rigid.skip excluded.down tail.down⟩
  | .take (body := body) (ts := ts) next => do
    let excluded ← impossible find env body ts rest
    let tail ← rigid find next
    return ⟨Rigid.take excluded.down tail.down⟩
  | .call (r := r) (nt := nt) (ρ := ρ) (args := args) (part := part) (ts := mid)
      (body := body) _ _ sub _ next => do
    let same ← forceMid find ρ (.call nt args) body (part ++ mid) rest mid
    let unique ← forceRule find (bindArgs c ρ args) nt part mid r
    let inner ← rigid find sub
    let tail ← rigid find next
    return ⟨Rigid.call same.down unique.down inner.down tail.down⟩
  | .token sub next => do
    let inner ← rigid find sub
    let tail ← rigid find next
    return ⟨by
      intro other
      cases other with
      | token inside later =>
        simp only [Derivation.forest,inner.down inside,tail.down later]⟩

/-- Certify uniqueness across *all* possible capture counts. The broader
grammar may in fact admit extra alternatives. If so, this certificate
may fail, and the caller may not infer an early error from the failure. -/
def unique (annex unicode sets named : Bool) (source : Source) (fuel : Nat)
    (d : Parse (config annex unicode named maxCaptures) .Pattern (arguments unicode sets named)
      (input source)) : Except Failure (PLift
        (∀ tree, accepted annex unicode sets named source tree → tree = root d)) := do
  let cfg := config annex unicode named maxCaptures
  let args := arguments unicode sets named
  let q : Chart.Query := ⟨.Pattern,bindArgs cfg (fun _ => false) args,input source⟩
  let find ← (Chart.cache cfg q fuel).mapError Failure.chart
  let certain ← rigid find d
  return ⟨by
    intro tree ok
    obtain ⟨other,rfl⟩ := accepted_wide ok
    have eq := certain.down other
    rw [root_forest,root_forest] at eq
    exact (List.cons.inj eq).1⟩

end Ecma262.RegExp.Reader
