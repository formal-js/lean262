module

public import Ecma262.Grammar.TemplateAudit.First

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.TemplateAudit
open Runtime.SourceAgreement.Localization
open Lexical Numerals Quoted
open StringNumeric (point tokens Base)
open Template

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Config} {k : NT} {ds rest : List Nat} {xs : List Node}

variable {a b src : Source} {g : Goal} {tail : Bool} {kind : Kind}

private theorem split (h : lexical c k src b) :
    ∃ a xs, src = a ++ b ∧ Hit c k (a.map Fin.val) (b.map Fin.val) xs := by
  obtain ⟨d⟩ := h
  obtain ⟨ts,eq⟩ := d.suffix
  obtain ⟨l,r,rfl,first,last⟩ := List.map_eq_append_iff.mp eq
  have same : r = b :=
    (List.map_inj_right (fun _ _ e => (List.cons.inj (Token.mk.inj e).1).1)).mp last
  subst r
  have match' : Match c [.call k []] (l.map Fin.val) (b.map Fin.val) d.forest := by
    refine ⟨l,b,rfl,rfl,?_⟩
    generalize tree : d.forest = ys
    rw [show input l ++ input b = input (l ++ b) from List.map_append.symm]
    exact ⟨d,tree⟩
  obtain ⟨xs,_,yes⟩ := match'.only
  exact ⟨l,xs,rfl,yes⟩

private theorem chain {target : NT}
    (rule : Rule.mk [] [.call k []] .always ∈ productions c target)
    (h : lexical c k (a ++ b) b) : lexical c target (a ++ b) b := by
  unfold lexical at *
  rw [show input (a ++ b) = input a ++ input b from List.map_append] at *
  obtain ⟨sub⟩ := h
  exact ⟨.call (part := input a) (ts := input b) rule (by simp) sub rfl .done⟩

private theorem goalRule (kind : Kind) (c : Config) :
    Rule.mk [] [.call kind.nt []] .always ∈ productions c kind.goal := by
  cases kind <;> first | exact .head _ | exact .tail _ (.head _)

theorem recognize (ok : allows g kind.isTail = true) (h : lexical c kind.nt (a ++ b) b) :
    lexical c g.nt (a ++ b) b := by
  have child := chain (goalRule kind c) h
  rw [← Kind.wrapper] at child
  generalize kind.isTail = t at child ok
  cases t with
  | false =>
    have common : lexical c .CommonToken (a ++ b) b :=
      chain (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) child
    apply chain _ common
    cases g <;> first | exact .tail _ (.tail _ (.tail _ (.head _))) | skip
    cases c with
    | mk annex mod _ _ _ _ =>
      cases annex <;> cases mod <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  | true =>
    apply chain _ child
    cases g <;> first | contradiction |
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem project (ok : allows g tail = true) (h : lexical c g.nt (opening tail :: src) b) :
    ∃ kind : Kind, ∃ a xs, kind.isTail = tail ∧ opening tail :: src = a ++ b ∧
      Hit c kind.nt (a.map Fin.val) (b.map Fin.val) xs := by
  obtain ⟨a,_,eq,w⟩ := split (lexical_goal ok h)
  obtain ⟨r,m,_,row⟩ := w.row
  cases tail with
  | false =>
    change r ∈ rulesTemplate at m
    rcases List.mem_cons.mp m with rfl|more
    · obtain ⟨xs,_,sub⟩ := row.only
      exact ⟨.single,a,xs,rfl,eq,sub⟩
    · cases List.mem_singleton.mp more
      obtain ⟨xs,_,sub⟩ := row.only
      exact ⟨.head,a,xs,rfl,eq,sub⟩
  | true =>
    change r ∈ rulesTemplateSubstitutionTail at m
    rcases List.mem_cons.mp m with rfl|more
    · obtain ⟨xs,_,sub⟩ := row.only
      exact ⟨.middle,a,xs,rfl,eq,sub⟩
    · cases List.mem_singleton.mp more
      obtain ⟨xs,_,sub⟩ := row.only
      exact ⟨.tail,a,xs,rfl,eq,sub⟩

theorem starts (h : Hit c kind.nt (a.map Fin.val) rest xs) :
    ∃ interior, a = opening kind.isTail :: interior := by
  obtain ⟨_,_,_,eq,_⟩ := component h
  cases a with
  | nil => contradiction
  | cons x xs =>
    have same : x = opening kind.isTail := Fin.ext ((List.cons.inj eq).1.trans kind.opener.symm)
    exact ⟨xs,by rw [same]⟩

/-- A generated lexical component is a longest input element in every
goal that admits its opening delimiter. In fact every competing
derivation consumes exactly the same input. -/
theorem longest (ok : allows g kind.isTail = true) (h : Hit c kind.nt (a.map Fin.val) (b.map Fin.val) xs) :
    Longest c g (a ++ b) a b ∧ ¬trivia c (a ++ b) b := by
  obtain ⟨more,rfl⟩ := starts h
  refine ⟨⟨rfl,List.cons_ne_nil _ _,recognize ok (hit_lexical h),?_,?_⟩,keep⟩
  · intro other lexical'
    obtain ⟨k,u,_,_,eq,p⟩ := project ok lexical'
    have shared : (opening kind.isTail :: more).map Fin.val ++ b.map Fin.val =
        u.map Fin.val ++ other.map Fin.val := by
      rw [← List.map_append,← List.map_append]
      exact congrArg _ eq
    obtain ⟨_,_,same,_⟩ := predict h p shared
    have eq' := congrArg List.length same
    simp only [List.length_map] at eq'
    exact Nat.le_of_eq eq'
  · intro number
    exact (no_number number).elim

/-- A parser component produces the corresponding scanner-level chain
with the same span, parameters and descendants. -/
theorem wrap {ts : Stream} (p : Parse c kind.nt [] ts) :
    ∃ q : Parse c kind.goal [] ts,
      root q = .production kind.goal ts clear [root p] := by
  cases p with
  | @call _ _ _ _ part _ _ _ m en sub ck next =>
    cases next
    refine ⟨.call (part := part) (ts := []) (goalRule kind c) (by simp)
      (.call (part := part) (ts := []) m en sub ck .done) rfl .done,?_⟩
    simp only [root,List.append_nil]
    rfl

/-- In the ordinary Div and RegExp goals the right brace is a token
by itself, even when the suffix would complete a template component. -/
theorem right_brace (later : g ≠ .initial) (off : allows g true = false) (c : Config) (rest : Source) :
    Longest c g (125 :: rest) [125] rest := by
  have one : lexical c .RightBracePunctuator ([125] ++ rest) rest :=
    ⟨.call (part := input [125]) (ts := input rest) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.chars (ps := [125]) (ts := input rest) rfl .done) rfl .done⟩
  refine ⟨rfl,by decide,?_,?_,fun num => (no_number (tail := true) num).elim⟩
  · apply chain _ one
    cases g <;> first | contradiction |
      exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) |
      exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) | skip
  · intro other hit
    obtain ⟨a,xs,eq,h⟩ := split (no_tail off hit)
    obtain ⟨r,m,_,row⟩ := h.row
    change r ∈ rulesRightBracePunctuator at m
    cases List.mem_singleton.mp m
    obtain ⟨text,_⟩ := row.raw.bare
    have val : a = [125] := (List.map_inj_right (fun _ _ => Fin.ext)).mp text
    subst a
    cases (List.cons.inj eq).2
    exact Nat.le_refl _

end Ecma262.Grammar.TemplateAudit
