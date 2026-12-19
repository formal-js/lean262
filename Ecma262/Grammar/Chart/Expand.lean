module

public import Ecma262.Grammar.Chart.SingleExpression.Replay

@[expose] public section

namespace Ecma262.Grammar.Chart

/-- The remaining part of a production is a continuation indexed by
the exact suffix it has to start on. A lexical token invokes the grammar
again on the individual code points of its text. -/
abbrev Finish (c : Config) (ρ : Env) (body : List Atom) (ts : Stream) :=
  (rest : Stream) → D c ρ body ts rest → List (Action c)

def sequence (c : Config) (ρ : Env) :
    (body : List Atom) → (ts : Stream) → Finish c ρ body ts → List (Action c)
  | [], ts, k => k ts .done
  | .word text :: body, t::ts, k =>
    if ok : t.text.map Fin.val = text then
      sequence c ρ body ts fun rest next => k rest (.word ok next)
    else []
  | .char kind :: body, ⟨[p],false,[]⟩ :: ts, k =>
    if ok : kind.accepts p then
      sequence c ρ body ts fun rest next => k rest (.char ok next)
    else []
  | .chars text :: body, ts, k =>
    let ps := (ts.take text.length).flatMap Token.text
    let more := ts.drop text.length
    if h : ps.map Fin.val = text ∧ ts = input ps ++ more then
      sequence c ρ body more fun rest next =>
        k rest (Eq.mp (congrArg (fun src => D c ρ (.chars text :: body) src rest) h.2.symm)
          (.chars h.1 next))
    else []
  | .look b choices :: body, ts, k =>
    if ok : choices.any (fun a => ahead a ts) = b then
      sequence c ρ body ts fun rest next => k rest (.look ok next)
    else []
  | .noLT :: body, ts, k =>
    if ok : sameLine ts then
      sequence c ρ body ts fun rest next => k rest (.noLT ok next)
    else []
  | .opt a :: body, ts, k =>
    sequence c ρ body ts (fun rest next => k rest (.skip next)) ++
      sequence c ρ (a :: body) ts (fun rest next => k rest (.take next))
  | .call nt args :: body, ts, k =>
    [.ask ⟨nt,bindArgs c ρ args,ts⟩ fun a =>
      sequence c ρ body a.rest (fun rest next => k rest (a.prepend next))]
  | .token nt args :: body, t::ts, k =>
    match SingleExpression.derive c ρ args nt t.text with
    | some read => sequence c ρ body ts fun rest next => k rest (.token read next)
    | none => [.ask ⟨nt,bindArgs c ρ args,input t.text⟩ fun a =>
      if complete : a.rest = [] then
        sequence c ρ body ts fun rest next => k rest (.token (a.complete complete) next)
      else []]
  | _, _, _ => []
termination_by body _ _ => sizeOf body
decreasing_by all_goals simp_wf; all_goals omega

def expand (c : Config) (q : Query) : List (Action c) :=
  let q := Snapshot.query q
  (productions c q.nt).attach.flatMap fun ⟨r,mem⟩ =>
    if active : ∀ pair ∈ r.conditions, q.env pair.1 = pair.2 then
      sequence c q.env r.rhs q.src fun rest d =>
        match accept c q r mem (fun p b h => active (p,b) h) rest d with
        | some ans => [.reply q ans]
        | none => []
    else []

end Ecma262.Grammar.Chart
