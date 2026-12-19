module

public import Ecma262.Runtime.DynamicEarlyAuditShape

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit
open Grammar SourceCode SourceAgreement.Localization ASI

variable {c : Config} {k : DynamicKind} {out : Grammar.Stream} {xs : List Node}

def wordCount : DynamicKind → Nat
  | .normal => 1
  | .generator | .asynchronous => 2
  | .asyncGenerator => 3

theorem StartNodes.count {head : List Node} {rest : Grammar.Stream}
    (h : StartNodes c k head rest) :
    (head.flatMap Node.span).length = wordCount k + (head.filter (·.symbol.isSome)).length := by
  cases h with
  | omitted keys => cases keys <;> rfl
  | named keys lic =>
    obtain ⟨_,rfl,_⟩ := ForSites.name lic
    cases keys <;> rfl

private theorem not_semi {t : Token} {u : List Nat} (eq : t.text.map Fin.val = u)
    (no : u ≠ [59]) : semi ≠ t := by
  rintro rfl
  exact no eq.symm

theorem StartWords.noSemi {words : Grammar.Stream} (h : StartWords k words) :
    semi ∉ words := by
  cases h with
  | ordinary fn => exact fun e => not_semi fn (by decide) (List.mem_singleton.mp e)
  | generator fn star => simp [not_semi fn (by decide),not_semi star (by decide)]
  | asynchronous a _ fn => simp [not_semi fn (by decide),not_semi a (by decide)]
  | asyncGenerator a _ fn star =>
    simp [not_semi fn (by decide),not_semi a (by decide),not_semi star (by decide)]

theorem StartNodes.noSemi {head : List Node} {rest : Grammar.Stream}
    (h : StartNodes c k head rest) : semi ∉ head.flatMap Node.span := by
  have flat (ts : Grammar.Stream) :
      (ts.map fun t => Node.terminal [t]).flatMap Node.span = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih => exact congrArg (t :: ·) ih
  cases h with
  | omitted keys => rw [flat]; exact keys.noSemi
  | named keys lic =>
    obtain ⟨t,rfl,ok⟩ := ForSites.name lic
    have no : semi ≠ t := by
      rintro rfl
      exact (by unfold ForSites.Name; decide : ¬ ForSites.Name semi) ok
    simp only [List.flatMap_append,flat,List.flatMap_cons,List.flatMap_nil,Node.span,
      List.append_nil,List.mem_append,List.mem_singleton]
    exact fun h => h.elim keys.noSemi no

namespace RawShape

variable (s : RawShape c k out xs)

def paramStart := (s.before.flatMap Node.span).length
def bodyStart := s.paramStart + s.params.length + 2

theorem param_offset : s.paramStart = wordCount k + (s.head.filter (·.symbol.isSome)).length + 1 := by
  simp [paramStart,before,Node.span,s.start.count]

theorem before_noSemi : semi ∉ s.before.flatMap Node.span := by
  simp [before,Node.span,s.start.noSemi,not_semi s.leftWord (by decide)]

theorem param_drop : out.drop s.paramStart =
    s.params ++ s.right :: s.openBrace :: (s.body ++ [s.closeBrace]) := by
  conv => lhs; arg 2; rw [s.tokens]
  simp [paramStart]

theorem param_span : (out.drop s.paramStart).take s.params.length = s.params := by
  rw [s.param_drop]; simp

theorem body_drop : out.drop s.bodyStart = s.body ++ [s.closeBrace] := by
  rw [bodyStart,←List.drop_drop,←List.drop_drop,s.param_drop]
  simp

theorem body_span : (out.drop s.bodyStart).take s.body.length = s.body := by
  rw [s.body_drop]; simp

theorem total_length : out.length = s.bodyStart + s.body.length + 1 := by
  have h := congrArg List.length s.tokens
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  unfold bodyStart paramStart
  omega

end RawShape


/-- Only the distinguished semicolon token can carry an insertion bit.
This projection of Steps also keeps track of the original input. -/
private inductive Origins : Grammar.Stream → List Bool → Grammar.Stream → Prop where
  | nil : Origins [] [] []
  | copy (tail : Origins ts bs src) : Origins (t :: ts) (false :: bs) (t :: src)
  | insert (tail : Origins ts bs src) : Origins (semi :: ts) (true :: bs) src

namespace Origins

private theorem of_steps (steps : Steps c g args prev src out bits rs) : Origins out bits src := by
  induction steps with
  | finish => exact .nil
  | eof => exact .insert .nil
  | copy _ _ ih => exact .copy ih
  | insert _ _ ih => exact .insert (.copy ih)

private theorem split {xs ys : Grammar.Stream} (h : Origins (xs ++ ys) bits src) :
    ∃ first rest tail, first.length = xs.length ∧ bits = first ++ rest ∧
      src = written first xs ++ tail ∧ Origins ys rest tail := by
  induction xs generalizing bits src with
  | nil => exact ⟨[],_,_,rfl,rfl,rfl,h⟩
  | cons t xs ih =>
    rw [List.cons_append] at h
    cases h with
    | copy next =>
      obtain ⟨first,rest,tail,len,rfl,rfl,last⟩ := ih next
      exact ⟨false :: first,rest,tail,congrArg Nat.succ len,rfl,rfl,last⟩
    | insert next =>
      obtain ⟨first,rest,tail,len,rfl,rfl,last⟩ := ih next
      exact ⟨true :: first,rest,tail,congrArg Nat.succ len,rfl,rfl,last⟩

private theorem unchanged {xs ys : Grammar.Stream} (h : Origins (xs ++ ys) bits src)
    (none : semi ∉ xs) :
    ∃ rest tail, bits = List.replicate xs.length false ++ rest ∧
      src = xs ++ tail ∧ Origins ys rest tail := by
  induction xs generalizing bits src with
  | nil => exact ⟨_,_,rfl,rfl,h⟩
  | cons t xs ih =>
    rw [List.cons_append] at h
    cases h with
    | copy next =>
      obtain ⟨rest,tail,rfl,rfl,last⟩ := ih next fun e => none (.tail _ e)
      exact ⟨rest,tail,by rw [List.length_cons,List.replicate_succ,List.cons_append],rfl,last⟩
    | insert => exact False.elim (none (.head _))

private theorem real {t : Token} (h : Origins (t :: ts) bits src)
    (no : semi ≠ t) : ∃ rest tail, bits = false :: rest ∧ src = t :: tail ∧
      Origins ts rest tail := by
  cases h with
  | copy next => exact ⟨_,_,rfl,rfl,next⟩
  | insert => contradiction

end Origins

namespace RawShape

variable (s : RawShape c k out xs)

/-- Splitting the insertion mask of the enclosing function gives two
exact windows. Delimiters, keywords, and the optional name are copies of
actual source tokens, even if the fragments contain inserted semicolons. -/
theorem windows (steps : Steps c g args prev src out bits rs) :
    ∃ pm bm : List Bool, pm.length = s.params.length ∧ bm.length = s.body.length ∧
      bits = List.replicate (s.before.flatMap Node.span).length false ++
        (pm ++ false :: false :: (bm ++ [false])) ∧
      src = s.before.flatMap Node.span ++ (written pm s.params ++
        s.right :: s.openBrace :: (written bm s.body ++ [s.closeBrace])) := by
  have origins := Origins.of_steps steps
  rw [s.tokens] at origins
  obtain ⟨_,_,rfl,rfl,parameters⟩ := origins.unchanged s.before_noSemi
  obtain ⟨pm,_,_,plen,rfl,rfl,right⟩ := parameters.split
  obtain ⟨_,_,rfl,rfl,opening⟩ := right.real (not_semi s.rightWord (by decide))
  obtain ⟨_,_,rfl,rfl,body⟩ := opening.real (not_semi s.openWord (by decide))
  obtain ⟨bm,_,_,blen,rfl,rfl,closing⟩ := body.split
  obtain ⟨_,_,rfl,rfl,last⟩ := closing.real (not_semi s.closeWord (by decide))
  cases last
  exact ⟨pm,bm,plen,blen,rfl,rfl⟩

end RawShape

end Ecma262.Runtime.DynamicEarlyAudit
