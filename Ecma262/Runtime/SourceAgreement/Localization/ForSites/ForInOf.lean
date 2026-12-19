module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Content

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Layouts Nesting Chains

def noLetBracket := [[Look.word [letWord],.word [[91]]]]
def noLet := [[Look.word [letWord]]]
def noLetOrAsyncOf := noLet ++ [[Look.word [Operators.asyncWord],.word [ofWord]]]
def noUsingOf := [[Look.word [usingWord],.word [ofWord]]]

def choices : List (List Atom) :=
  [Atom.look false noLetBracket :: leftRow false, varRow false, declRow false,
   Atom.look false noLetOrAsyncOf :: leftRow true, varRow true,
   Atom.look false noUsingOf :: declRow true,
   Atom.look false noLet :: leftRow true, annexRow]

theorem contents (m : row ∈ choices) (d : Der c env row ts rest) :
    Content c env ts rest (view d.forest) := by
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases d with
    | look h next =>
      refine leftHead next (show NotLet _ from ?_)
      rintro a b more rfl k l
      simp [noLetBracket,ahead,k,l] at h
  · exact varHead d
  · exact declHead d (by intro bad;contradiction)
  · cases d with
    | look h next =>
      refine leftHead next (show NoLet _ from ?_)
      rintro a more rfl k
      unfold spellingOf at k
      simp [noLetOrAsyncOf,noLet,ahead,k] at h
  · exact varHead d
  · cases d with
    | look h next =>
      apply declHead next
      rintro _ a b more rfl k l
      simp [noUsingOf,ahead,k,l] at h
  · cases d with
    | look h next =>
      refine leftHead next (show NoLet _ from ?_)
      rintro a more rfl k
      unfold spellingOf at k
      simp [noLet,ahead,k] at h
  · exact annexHead d

def supported : List Atom → Bool
  | .word [102,111,114] :: .word [40] :: row
  | .word [102,111,114] :: .word [97,119,97,105,116] :: .word [40] :: row =>
    choices.contains row
  | _ => false

private theorem supportedRules (c : Config) :
    (productions c .ForInOfStatement).all fun r => supported r.rhs := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

inductive Loop (c : Config) (env : Env) (rest : Stream) : Stream → View → Prop
  | ordinary (openWord : spellingOf op = [40]) (body : Content c env ts rest v) :
      Loop c env rest (t :: op :: ts) (word :: word :: v)
  | awaitLoop (key : spellingOf a = awaitWord) (body : Content c env ts rest v) :
      Loop c env rest (t :: a :: op :: ts) (word :: word :: word :: v)

theorem Loop.unique (p : Loop c env rest ts x) (q : Loop c env rest ts y) : x = y := by
  cases p with
  | ordinary w a =>
    cases q with
    | ordinary _ b => cases a.unique b;rfl
    | awaitLoop k _ => rw [w] at k;contradiction
  | awaitLoop k a =>
    cases q with
    | awaitLoop _ b => cases a.unique b;rfl
    | ordinary w _ => rw [w] at k;contradiction

theorem extract (p : Licensed c .ForInOfStatement env ts rest xs) :
    Loop c env rest (ts ++ rest) (view xs) := by
  obtain ⟨r,m,_,_,d,rfl⟩ := p
  have ok := List.all_eq_true.mp (supportedRules c) _ m
  generalize ts ++ rest = whole at d ⊢
  generalize r.rhs = row at d ok
  change supported row = true at ok
  unfold supported at ok
  split at ok
  · cases d with
    | word _ next =>
      cases next with
      | word w more => exact .ordinary w (contents (List.contains_iff_mem.mp ok) more)
  · cases d with
    | word _ next =>
      cases next with
      | word w tail =>
        cases tail with
        | word _ more => exact .awaitLoop w (contents (List.contains_iff_mem.mp ok) more)
  · contradiction

theorem forInOfStable : Statements.Stable .ForInOfStatement := by
  intro c env ts rest xs ys p q
  exact same ((extract p).unique (extract q))

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
