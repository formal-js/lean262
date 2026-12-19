module

public import Ecma262.Grammar.Chart
public import Ecma262.Grammar.Chart.Lexer.Coverage
public import Std.Data.DHashMap.Basic
import Std.Data.DHashMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart
namespace Verify

abbrev Table (c : Config) := Std.DHashMap Query (Bucket c)

def endpoints (t : Table c) (q : Query) : Option (List Stream) :=
  (t.get? q).map (fun bucket => bucket.answers.map Reply.rest)

def combine (a b : Option (List Stream)) : Option (List Stream) := do
  return (← a) ++ (← b)

def concat (f : Stream → Option (List Stream)) : List Stream → Option (List Stream)
  | [] => some []
  | x :: xs => combine (f x) (concat f xs)

/-- Replay an RHS against claimed endpoints, checking that each
nonterminal reached has a row. None reports missing information. An
empty list reports no endpoints. This traversal never recurses through
a nonterminal, even when a production is left-recursive. -/
def walk (t : Table c) (ρ : Env) : List Atom → Stream → Option (List Stream)
  | [], ts => some [ts]
  | .word text :: more, x :: ts =>
    if x.text.map Fin.val = text then walk t ρ more ts else some []
  | .char kind :: more, ⟨[p],false,[]⟩ :: ts =>
    if kind.accepts p then walk t ρ more ts else some []
  | .chars text :: more, ts =>
    let ps := (ts.take text.length).flatMap Token.text
    if ps.map Fin.val = text ∧ ts = input ps ++ ts.drop text.length then
      walk t ρ more (ts.drop text.length)
    else some []
  | .noLT :: more, ts => if sameLine ts then walk t ρ more ts else some []
  | .look b choices :: more, ts =>
    if choices.any (fun a => ahead a ts) = b then walk t ρ more ts else some []
  | .opt a :: more, ts => combine (walk t ρ more ts) (walk t ρ (a::more) ts)
  | .call nt args :: more, ts =>
    (endpoints t ⟨nt,bindArgs c ρ args,ts⟩).bind (concat (walk t ρ more))
  | .token nt args :: more, x :: ts => do
    if (SingleExpression.derive c ρ args nt x.text).isSome then walk t ρ more ts
    else
      let ends ← endpoints t ⟨nt,bindArgs c ρ args,input x.text⟩
      if [] ∈ ends then walk t ρ more ts else some []
  | _, _ => some []
termination_by body _ => sizeOf body
decreasing_by all_goals simp_wf; all_goals omega

/-- The usual unconditional rule does not need a spelling of the
matched prefix. This matters especially for left-recursive lists. -/
private def checkSpan (c : Config) (src rest : Stream) : Condition → Bool
  | .always => true
  | cond => cond.holds c (spelling (src.take (src.length - rest.length)))

private theorem checkSpan_eq (c : Config) (src rest : Stream) (cond : Condition) :
    checkSpan c src rest cond = cond.holds c (spelling (src.take (src.length - rest.length))) := by
  cases cond <;> rfl

private def equalSuffix (a b : Stream) : Bool :=
  @decide (a = b) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b
    (fun _ => inferInstanceAs (Decidable (a = b))))

private theorem equalSuffix_eq (a b : Stream) : equalSuffix a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp [equalSuffix]

def ruleOK (t : Table c) (q : Query) (bucket : Bucket c q) (r : Rule) : Bool :=
  if ∀ pair ∈ r.conditions, q.env pair.1 = pair.2 then
    match walk t q.env r.rhs q.src with
    | none => false
    | some ys => ys.all fun rest =>
      !checkSpan c q.src rest r.check || bucket.answers.any fun a => equalSuffix a.rest rest
  else true

def closed (t : Table c) : Bool :=
  t.toList.all fun row => (productions c row.1.nt).all (ruleOK t row.1 row.2)

theorem concat_cases {f : Stream → Option (List Stream)} {ys out : List Stream}
    (ok : concat f ys = some out) (member : y ∈ ys) :
    ∃ zs, f y = some zs ∧ ∀ z ∈ zs, z ∈ out := by
  induction ys generalizing out with
  | nil => contradiction
  | cons a rest ih =>
    rw [concat,combine] at ok
    cases left : f a <;> cases right : concat f rest <;> simp [left,right] at ok
    subst out
    rcases List.mem_cons.mp member with rfl|mem
    · exact ⟨_,left,fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨zs,found,sub⟩ := ih right mem
      exact ⟨_,found,fun z h => List.mem_append_right _ (sub z h)⟩

theorem single {t : Table c} {ρ : Env} {ends : List Stream}
    (known : endpoints t ⟨nt,bindArgs c ρ args,ts⟩ = some ends) :
    walk t ρ [.call nt args] ts = some ends := by
  rw [walk,known,Option.bind_some]
  clear known
  induction ends with
  | nil => rfl
  | cons y ys ih =>
    simp [concat,combine,walk,ih]

theorem call_closed {t : Table c} (ok : closed t = true)
    {part ts : Stream} {ρ : Env} {args : List Argument} {r : Rule}
    (known : endpoints t ⟨nt,bindArgs c ρ args,part ++ ts⟩ = some ends)
    (mem : r ∈ productions c nt)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → bindArgs c ρ args p = b)
    (checked : r.check.holds c (spelling part))
    (ih : ∀ ys, walk t (bindArgs c ρ args) r.rhs (part ++ ts) = some ys → ts ∈ ys) :
    ts ∈ ends := by
  let q : Query := ⟨nt,bindArgs c ρ args,part ++ ts⟩
  change endpoints t q = some ends at known
  unfold endpoints at known
  cases row : t.get? q with
  | none => rw [row] at known; contradiction
  | some bucket =>
    rw [row,Option.map_some] at known
    cases known
    have member : ⟨q,bucket⟩ ∈ t.toList := Std.DHashMap.mem_toList_iff_get?_eq_some.mpr row
    have rules := List.all_eq_true.mp ok _ member
    have valid : ruleOK t q bucket r = true := List.all_eq_true.mp rules r mem
    have active : ∀ pair ∈ r.conditions, q.env pair.1 = pair.2 := by
      rintro ⟨p,b⟩ h
      exact enabled p b h
    rw [ruleOK,ite_eq_left active] at valid
    cases found : walk t q.env r.rhs q.src with
    | none => rw [found] at valid; contradiction
    | some ys =>
      rw [found] at valid
      have hit := List.all_eq_true.mp valid ts (ih ys found)
      simp [checkSpan_eq,equalSuffix_eq,q,checked] at hit
      exact List.mem_map.mpr hit

theorem flat_input (ps : Source) : (input ps).flatMap Token.text = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p) ih

theorem combined {a b out} (ok : combine a b = some out) :
    ∃ xs ys, a = some xs ∧ b = some ys ∧ out = xs ++ ys := by
  cases a <;> cases b <;> simp [combine] at *
  exact ok.symm

theorem chars_case (ts : Stream) (ps : Source) :
    ((input ps ++ ts).take (ps.map Fin.val).length).flatMap Token.text = ps ∧
    (input ps ++ ts).drop (ps.map Fin.val).length = ts := by
  rw [List.length_map,show ps.length = (input ps).length by simp [input],
    List.take_left,List.drop_left,flat_input]
  exact ⟨rfl,rfl⟩

/-- Completeness does not assume an unambiguous grammar, productive
cycles or any bound on the depth of a source derivation. -/
theorem complete {t : Table c} (ok : closed t = true)
    (d : D c ρ body ts rest) (ends : List Stream)
    (done : walk t ρ body ts = some ends) : rest ∈ ends := by
  induction d generalizing ends with
  | done => rw [walk] at done; cases done; exact .head _
  | @chars text _ _ ts _ ps h _ ih =>
    subst text
    rw [walk] at done
    obtain ⟨left,right⟩ := chars_case ts ps
    simp only [left,right,true_and,ite_true] at done
    exact ih _ done
  | word h _ ih | char h _ ih | noLT h _ ih | look h _ ih =>
    rw [walk,ite_eq_left h] at done
    exact ih _ done
  | skip _ ih =>
    rw [walk] at done
    obtain ⟨xs,ys,hx,_,rfl⟩ := combined done
    exact List.mem_append_left ys (ih xs hx)
  | take _ ih =>
    rw [walk] at done
    obtain ⟨xs,ys,_,hy,rfl⟩ := combined done
    exact List.mem_append_right xs (ih ys hy)
  | @call nt r ρ args part ts body rest rule enabled _ checked _ sub next =>
    rw [walk] at done
    cases known : endpoints t ⟨nt,bindArgs c ρ args,part ++ ts⟩ with
    | none => rw [known] at done; contradiction
    | some ys =>
      rw [known,Option.bind_some] at done
      have mem := call_closed ok known rule enabled checked sub
      obtain ⟨zs,valid,included⟩ := concat_cases done mem
      exact included _ (next zs valid)
  | @token ρ nt args body ts rest x _ _ sub next =>
    rw [walk] at done
    split at done
    · exact next _ done
    cases known : endpoints t ⟨nt,bindArgs c ρ args,input x.text⟩ with
    | none => rw [known] at done; contradiction
    | some ys =>
      have hit := sub ys (single known)
      simp [known,hit] at done
      exact next _ done

theorem covers {t : Table c} (ok : closed t = true) (q : Query) (b : Bucket c q)
    (found : t.get? q = some b) : Covers c q b.answers := by
  rintro ρ nt args ts rest rfl d
  have row : endpoints t ⟨nt,bindArgs c ρ args,ts⟩ = some (b.answers.map Reply.rest) := by
    rw [endpoints,found]; rfl
  exact List.mem_map.mp (complete ok d _ (single row))

end Verify

inductive CheckFailure where
  | exhausted
  | missingRoot
  | incomplete
  deriving Repr

def lookup (c : Config) (fuel : Nat) : Lookup c CheckFailure := fun q => do
  let .ok chart := fill c fuel {pending := [.ask q (fun _ => [])]}
    | throw .exhausted
  match found : chart.table.get? q with
  | none => throw .missingRoot
  | some b =>
    if ok : Verify.closed chart.table then return ⟨b.answers,Verify.covers ok q b found⟩
    else throw .incomplete

end Ecma262.Grammar.Chart
