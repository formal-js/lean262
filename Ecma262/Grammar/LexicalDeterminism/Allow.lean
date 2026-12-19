module

public import Ecma262.Grammar.LexicalDeterminism.Sites

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.LexicalDeterminism
open ASI LexicalAudit

private theorem empty_guard {a : Atom} (h : single a = false)
    (d : Derives c env [a] (part ++ rest) rest) :
    part = [] ∧ sensitiveAtom a = true := by
  induction a with
  | look b alts =>
    obtain ⟨x⟩ := d
    generalize eq : part ++ rest = ts at x
    cases x with
    | look _ next =>
      cases next
      exact ⟨List.append_cancel_right eq,by simp [sensitiveAtom, show alts.all guarded = false from h,single]⟩
  | opt a ih =>
    obtain ⟨x⟩ := d
    generalize eq : part ++ rest = ts at x
    cases x with
    | skip next =>
      cases next
      have no : ∀ (a : Atom), single a = false → sensitiveAtom a = true := by
        intro a
        induction a with
        | opt _ ih => exact ih
        | look _ _ => simp [single,sensitiveAtom]
        | _ => intro impossible;contradiction
      exact ⟨List.append_cancel_right eq,no _ h⟩
    | take next =>
      subst ts
      exact ih h ⟨next⟩
  | _ => contradiction

private theorem alternate (site : Sensitive t u)
    (obs : SameAsync t left right)
    (path : Reaches c t left env parent body before role gap kind)
    (ok : body.all valid = true) (ordinary : gap = false) :
    Possible c t right env parent body before ∨ Blocked body before := by
  induction path with
  | word h => exact .inl ⟨_,_,.word h⟩
  | token lex => exact .inl ⟨_,_,.token lex⟩
  | @prior env a part before parent body role gap kind past path ih =>
    obtain ⟨head,more⟩ := Bool.and_eq_true_iff.mp ok
    rcases ih more ordinary with reachable|blocked
    · by_cases support : Permit t left right before [a]
      · obtain ⟨d⟩ := past
        exact .inl (Possible.prior (preceding d (by simpa using head) support rfl rfl) reachable)
      have nil : before = [] := Classical.byContradiction fun ne => support (.inr (.inl ne))
      have notSingle : single a = false := Bool.eq_false_iff.mpr fun one =>
        support (.inr (.inr ⟨by simp [shielded,one],obs⟩))
      obtain ⟨rfl,hit⟩ := empty_guard notSingle past
      subst before
      exact .inr (.atStart hit)
    · exact .inr (.prior (consumed past) blocked)
  | take _ ih =>
    have head := (Bool.and_eq_true_iff.mp ok).1
    rcases ih (by simp only [List.all_cons,List.all_nil,Bool.and_true];exact head) ordinary with
      ⟨_,_,d⟩|blocked
    · exact .inl ⟨_,_,.take d⟩
    · cases blocked with
      | atStart hit => exact .inr (.atStart hit)
      | prior _ impossible => cases impossible
  | call rule enabled check _ ih =>
    have syn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    rcases ih (valid_rule syn rule) ordinary with reachable|blocked
    · exact .inl (Possible.enter rule enabled (acceptance (syntax_rule syn rule) check right) reachable)
    · exact fallback site blocked syn rule enabled
  | restricted => contradiction

theorem allow_after (syn : syntactic goal = true)
    (path : atToken c goal args before t out role false kind)
    (steps : Steps c goal args (before ++ [t]) xs out ms rs) :
    allowed c goal args before t xs ∨ (goal = .ExpressionStatement ∧ before = []) := by
  by_cases ok : Stable t out xs
  · exact .inl ⟨_,_,_,token_transport syn path ok⟩
  obtain ⟨u,tail,rest,rfl,rfl,site,_⟩ := observation_change steps ok
  have obs : SameAsync t out (u :: tail) := by
    generalize eq : before ++ [t] = prior at steps
    cases steps with
    | insert =>
      unfold SameAsync
      apply Bool.eq_iff_iff.mpr
      simp [Pair.match_iff,site.1,semi,Pair.second]
  have good : [.call goal args].all valid = true := by
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    exact Bool.and_eq_true_iff.mpr ⟨syn,rfl⟩
  rcases alternate site obs path good rfl with ⟨_,_,d⟩|blocked
  · exact .inl ⟨_,_,_,d⟩
  · cases blocked with
    | atStart hit =>
      exact .inr ⟨by cases goal <;> first | rfl | contradiction,rfl⟩
    | prior _ impossible => cases impossible

end Ecma262.Grammar.LexicalDeterminism
