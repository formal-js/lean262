module

public import Ecma262.RegExp.AnnexAudit
public import Ecma262.RegExp.AnnexAudit.Priority

@[expose] public section

namespace Ecma262.RegExp.AnnexAudit
open Grammar PatternGrammar
namespace Counterexample
open AnnexAudit.Priority (cfg Word spelled)
open PatternGrammar.Priority (contender eligible obeys eligible_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def expression : Source := [40,63,61,92,98,42,41] -- (?=\b*)
def inner : Source := [92,98,42,41]
def env : Env := fun _ => false

def boundary {e : Env} (args : List Argument) :
    Derivation cfg (productions cfg) e [.call .Assertion args] (input inner) (input [42,41]) := by
  exact .call (part := input [92,98]) (ts := input [42,41])
    (r := ⟨[],[.chars [92,98]],.always⟩) (.tail _ (.tail _ (.head _))) (by simp)
    (.chars (ps := [92,98]) (ts := input [42,41]) rfl .done) rfl .done

theorem ordered_boundary {e : Env} (args : List Argument) :
    recursivelyOrdered (boundary (e := e) args) := by
  apply ordered_recursively
  refine ⟨?_,trivial,trivial⟩
  intro _
  refine ⟨rulesAssertion_B.take 2,rulesAssertion_B.drop 3,rfl,?_⟩
  rintro prior mem ⟨_,_,_,_,_,⟨d⟩⟩
  have test := AnnexAudit.Priority.prior_possible d
  simp [rulesAssertion_B] at mem
  rcases mem with rfl|rfl <;> contradiction

def byAssertion (r : Rule) : Bool :=
  match r.rhs with
  | [.call .Assertion _] => true
  | _ => false

theorem must_be_boundary {e : Env} {r : Rule}
    (er : eligible cfg ⟨.Term,e,input inner,r⟩)
    (mr : contender cfg (eligible cfg) e (input inner) r) :
    byAssertion r := by
  cases h : e .UnicodeMode with
  | true =>
    have eq : r = rulesTerm_B[0] := by
      refine unique_eligible rfl er ((eligible_iff _ _).mpr ?_) mr ?_
      · exact fun _ => ⟨[],rulesTerm_B.drop 1,rfl,by simp⟩
      · refine ⟨?_,input [92,98],input [42,41],rfl,rfl,boundary _,ordered_boundary _⟩
        intro p b mem
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact h
    rw [eq];rfl
  | false =>
    have eq : r = rulesTerm_B[4] := by
      refine unique_eligible rfl er ((eligible_iff _ _).mpr ?_) mr ?_
      · intro _
        refine ⟨rulesTerm_B.take 4,rulesTerm_B.drop 5,rfl,?_⟩
        rintro prior mem ⟨enable,part,rest,split,check,d,_⟩
        exact AnnexAudit.Priority.excluded e h (input inner) prior
          (List.all_eq_true.mp
            (show (rulesTerm_B.take 4).all (AnnexAudit.Priority.absent (spelling (input inner))) from rfl)
            _ mem) ⟨enable,part,rest,split,check,⟨d⟩⟩
      · refine ⟨?_,input [92,98],input [42,41],rfl,rfl,boundary _,ordered_boundary _⟩
        intro p b mem
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
        exact h
    rw [eq];rfl

/-- Constraints on the remainder of the test input, proved closed under
the grammar below. They do not assume a bound on derivation height. -/
def atBoundary : Word := [92,98,42,41]
def atStar : Word := [42,41]

def constraints : List (NT × Word × List Word) :=
  [(.QuantifiableAssertion,expression.map Fin.val,[]),
   (.Disjunction,atBoundary,[atBoundary,atStar]),
   (.Alternative,atBoundary,[atBoundary,atStar]),
   (.Term,atBoundary,[atStar]),(.Term,atStar,[]),
   (.Assertion,atBoundary,[atStar]),(.Assertion,atStar,[]),
   (.QuantifiableAssertion,atBoundary,[]),(.QuantifiableAssertion,atStar,[]),
   (.Atom,atStar,[]),(.ExtendedAtom,atStar,[]),(.CharacterClass,atStar,[]),
   (.PatternCharacter,atStar,[]),(.ExtendedPatternCharacter,atStar,[]),
   (.InvalidBracedQuantifier,atStar,[]),(.SourceCharacter,atStar,[[41]])]

def callOK (nt : NT) (s rest : Word) : Bool :=
  constraints.all fun (tag,pos,ends) => tag != nt || pos != s || ends.contains rest

def ruleOK (nt : NT) (s : Word) (r : Rule) : Bool :=
  nt != .Term || s != atBoundary || byAssertion r

def symbol (a : Atom) (part rest : Word) : Bool :=
  match a with
  | .call nt _ => callOK nt (part ++ rest) rest
  | .chars w => part == w
  | .char _ => part.length == 1
  | _ => true

def bodyOK : List Atom → Word → Word → Bool
  | [],part,_ => part.isEmpty
  | a::as,part,rest =>
    (List.range (part.length+1)).any fun i => symbol a (part.take i) (part.drop i ++ rest)
      && bodyOK as (part.drop i) rest

def verified (entry : NT × Word × List Word) :=
  let s := entry.2.1
  (List.range (s.length+1)).all fun i =>
    entry.2.2.contains (s.drop i) || (productions cfg entry.1).all fun r =>
      !(ruleOK entry.1 s r && r.check.holds cfg (s.take i) && bodyOK r.rhs (s.take i) (s.drop i))

theorem closed : constraints.all verified := by decide +kernel

theorem close (mem : r ∈ productions cfg nt) (ok : ruleOK nt (part ++ rest) r)
    (check : r.check.holds cfg part) (fits : bodyOK r.rhs part rest) :
    callOK nt (part ++ rest) rest := by
  apply List.all_eq_true.mpr
  rintro ⟨n,s,ends⟩ member
  by_cases en : n = nt
  · subst n
    by_cases ep : s = part ++ rest
    · subst s
      have cert := List.all_eq_true.mp closed _ member
      have hit := List.all_eq_true.mp cert part.length
        (List.mem_range.mpr (show part.length < (part ++ rest).length + 1 from by simp; omega))
      simp only [List.take_left,List.drop_left] at hit
      rcases Bool.or_eq_true_iff.mp hit with h|miss
      · exact Bool.or_eq_true_iff.mpr (.inr h)
      · have no := List.all_eq_true.mp miss _ mem
        simp [ok,check,fits] at no
    · simp [ep]
  · simp [en]

theorem cons (head : symbol a xs (ys ++ rest)) (tail : bodyOK as ys rest) :
    bodyOK (a::as) (xs ++ ys) rest := by
  refine List.any_eq_true.mpr ⟨xs.length,List.mem_range.mpr (by simp;omega),?_⟩
  rw [List.take_left,List.drop_left]
  exact Bool.and_eq_true_iff.mpr ⟨head,tail⟩

theorem optional (h : bodyOK (a::as) part rest) : bodyOK (.opt a :: as) part rest := by
  obtain ⟨i,mem,hit⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨i,mem,Bool.and_eq_true_iff.mpr ⟨rfl,(Bool.and_eq_true_iff.mp hit).2⟩⟩

def SourceStream (ts : Grammar.Stream) := ∃ ps, ts = input ps

theorem SourceStream.skip (valid : SourceStream (part ++ rest)) : SourceStream rest := by
  obtain ⟨ps,h⟩ := valid
  refine ⟨ps.drop part.length,?_⟩
  have eq := congrArg (List.drop part.length) h
  rw [List.drop_left] at eq
  simpa [input] using eq

theorem SourceStream.eq (valid : SourceStream ts) (h : spelling ts = atBoundary) :
    ts = input inner := by
  obtain ⟨ps,rfl⟩ := valid
  rw [spelled] at h
  have inj (xs ys : Source) (same : xs.map Fin.val = ys.map Fin.val) : xs = ys := by
    induction xs generalizing ys with
    | nil => simpa using same.symm
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨a,b⟩ := List.cons.inj same
        rw [Fin.ext a,ih ys b]
  have same : ps = inner := inj ps inner h
  rw [same]

theorem restricted_rule (_mem : r ∈ productions cfg nt)
    (enabled : ∀ p b, (p,b) ∈ r.conditions → e p = b)
    (d : Derivation cfg (productions cfg) e r.rhs (part ++ suffix) suffix)
    (check : r.check.holds cfg (spelling part))
    (selected : orderedChoice cfg nt → eligible cfg ⟨nt,e,part ++ suffix,r⟩)
    (nested : recursivelyOrdered d)
    (valid : SourceStream (part ++ suffix)) :
    ruleOK nt (spelling (part ++ suffix)) r := by
  by_cases target : nt = .Term
  · subst nt
    by_cases site : spelling (part ++ suffix) = atBoundary
    · have hit : contender cfg (eligible cfg) e (part ++ suffix) r :=
        ⟨enabled,part,suffix,rfl,check,d,nested⟩
      have yes := selected rfl
      rw [valid.eq site] at hit yes
      exact Bool.or_eq_true_iff.mpr (.inr (must_be_boundary yes hit))
    · simp [ruleOK,site]
  · simp [ruleOK,target]

theorem sound (d : Derivation cfg (productions cfg) e body src rest) (ordered : recursivelyOrdered d)
    (valid : SourceStream src) :
    ∃ w : Word, spelling src = w ++ spelling rest ∧ bodyOK body w (spelling rest) := by
  induction d with
  | done => exact ⟨[],rfl,rfl⟩
  | @chars _ _ _ ts _ ps eq _ ih =>
    obtain ⟨w,hw,h⟩ := ih ordered valid.skip
    have head := spelled ps
    refine ⟨_,?_,cons (xs := ps.map Fin.val) (by simp [symbol,eq]) h⟩
    simp only [spelling,List.flatMap_append,List.append_assoc] at *
    rw [head,hw]
  | @word _ _ _ ts _ t eq _ ih | @token _ _ _ _ ts _ t _ _ _ ih =>
    obtain ⟨w,hw,h⟩ := ih (by first | exact ordered.2 | exact ordered)
      (SourceStream.skip (part := [t]) valid)
    refine ⟨_,?_,cons (xs := t.text.map Fin.val) rfl h⟩
    simp only [spelling,List.flatMap_cons,List.append_assoc] at *
    rw [hw]
  | @char _ _ _ ts _ p _ _ ih =>
    obtain ⟨w,hw,h⟩ := ih ordered (SourceStream.skip (part := input [p]) valid)
    exact ⟨_,by simp [spelling] at *; exact hw,cons (xs := [p.val]) rfl h⟩
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    obtain ⟨w,hw,h⟩ := ih ordered valid
    exact ⟨_,hw,cons (xs := []) rfl h⟩
  | take _ ih =>
    obtain ⟨w,hw,h⟩ := ih ordered valid
    exact ⟨_,hw,optional h⟩
  | @call nt r env args part ts body rest mem enabled sub check _ inside next =>
    obtain ⟨first,innerOrder,nextOrder⟩ := ordered
    have allowed := restricted_rule mem enabled sub check first innerOrder valid
    obtain ⟨word,eq,fit⟩ := inside innerOrder valid
    have same : spelling part = word := List.append_cancel_right (by
      simpa only [spelling,List.flatMap_append] using eq)
    subst word
    obtain ⟨w,hw,h⟩ := next nextOrder valid.skip
    rw [eq] at allowed
    have ok := close mem allowed check fit
    rw [hw] at ok eq
    exact ⟨_,by rw [eq,List.append_assoc],cons (xs := spelling part) ok h⟩

theorem no_prioritized_match :
    ¬contender cfg (eligible cfg) env (input expression) rulesAssertion_B[6] := by
  rintro ⟨_,_,rest,_,_,d,ok⟩
  obtain ⟨w,eq,h⟩ := sound d ok ⟨_,rfl⟩
  rw [spelled] at eq
  have bad : ∀ i ∈ List.range ((expression.map Fin.val).length+1),
      ¬ bodyOK rulesAssertion_B[6].rhs ((expression.map Fin.val).take i)
        ((expression.map Fin.val).drop i) := by decide +kernel
  rw [eq] at bad
  have result := bad w.length (List.mem_range.mpr (by simp;omega))
  rw [List.take_left,List.drop_left] at result
  exact result h

/-- A raw derivation reads the boundary escape as an identity escape
and attaches a star to it. This is possible only if one ignores the
priority of Assertion over ExtendedAtom in the inner Term. -/
def raw : Derivation cfg (productions cfg) env rulesAssertion_B[6].rhs (input expression) [] := by
  refine .call (part := input expression) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  refine .chars (ps := [40,63,61]) (ts := input inner) rfl ?_
  refine .call (part := input [92,98,42]) (ts := input [41]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [41]) (ts := []) rfl .done)
  refine .call (part := input [92,98,42]) (ts := input [41])
    (r := rulesAlternative[1]) (.tail _ (.head _)) (by simp [rulesAlternative]) ?_ rfl .done
  refine .call (part := []) (ts := input inner) (r := ⟨[],[],.always⟩)
    (.head _) (by simp) .done rfl ?_
  refine .call (part := input [92,98,42]) (ts := input [41])
    (r := rulesTerm_B[5]) (by exact List.getElem_mem ..) ?_ ?_ rfl .done
  · simp only [rulesTerm_B,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
    rintro _ _ ⟨⟩; rfl
  refine .call (part := input [92,98]) (ts := input [42,41])
    (r := rulesExtendedAtom[1]) (by exact List.getElem_mem ..) (by simp [rulesExtendedAtom]) ?_ rfl ?_
  · refine .chars (ps := [92]) (ts := input [98,42,41]) rfl ?_
    refine .call (part := input [98]) (ts := input [42,41])
      (r := rulesAtomEscape_B[3]) (by exact List.getElem_mem ..) (by simp [rulesAtomEscape_B]) ?_ rfl .done
    refine .call (part := input [98]) (ts := input [42,41])
      (r := rulesCharacterEscape_B[6]) (by exact List.getElem_mem ..) (by simp [rulesCharacterEscape_B])
      ?_ rfl .done
    refine .call (part := input [98]) (ts := input [42,41])
      (r := rulesIdentityEscape_B[2]) (by exact List.getElem_mem ..) ?_ ?_ rfl .done
    · simp only [rulesIdentityEscape_B,List.getElem_cons_succ,List.getElem_cons_zero,List.mem_singleton]
      rintro _ _ ⟨⟩;rfl
    refine .call (part := input [98]) (ts := input [42,41])
      (r := rulesSourceCharacterIdentityEscape[0]) (.head _) ?_ ?_ rfl .done
    · simp only [rulesSourceCharacterIdentityEscape,List.getElem_cons_zero,List.mem_singleton]
      rintro _ _ ⟨⟩;rfl
    exact .call (part := input [98]) (ts := input [42,41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.char (p := 98) rfl .done) rfl .done
  iterate 2
    refine .call (part := input [42]) (ts := input [41]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
  exact .chars (ps := [42]) (ts := input [41]) rfl .done

theorem raw_match : matchesRule cfg (productions cfg) env (input expression) rulesAssertion_B[6] := by
  refine ⟨?_,input expression,[],rfl,rfl,⟨raw⟩⟩
  intro p b mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  rfl

/-- An actual difference between the two *candidate* tests at a
position with the suffix (?=\b*), for instance after the empty capture
in ()(?=\b*). This does not claim different top-level acceptance. -/
theorem distinct_tests :
    matchesRule cfg (productions cfg) env (input expression) rulesAssertion_B[6] ∧
    ¬contender cfg (eligible cfg) env (input expression) rulesAssertion_B[6] :=
  ⟨raw_match,no_prioritized_match⟩

end Counterexample
end Ecma262.RegExp.AnnexAudit
