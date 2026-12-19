module

public import Ecma262.Runtime.SourceAgreement.Localization.Native

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Reachable
open Grammar LexicalAudit Layouts SourceRejection SourceCode

def external : NT → Bool
  | .NativeFunction | .NativeFunctionAccessor => true
  | _ => false

private def permitted : Atom → Bool
  | .call nt _ => !external nt
  | _ => true

def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
    let nt := NT.ofNat i
    external nt || (rows c nt).all fun row => row.all permitted

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

def Internal : Node → Prop
  | .production nt .. => external nt = false
  | _ => True

private theorem allowed (h : Fits c env slots xs) (ok : slots.all permitted = true) :
    ∀ x ∈ xs, Internal x := by
  induction h with
  | done => simp
  | word _ _ ih | token _ ih =>
    intro _ m
    rcases List.mem_cons.mp m with rfl | sub
    · trivial
    exact ih (Bool.and_eq_true_iff.mp ok).2 _ sub
  | call _ _ _ ih =>
    intro _ m
    rcases List.mem_cons.mp m with rfl | sub
    · simpa only [Internal,permitted,Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).1
    exact ih (Bool.and_eq_true_iff.mp ok).2 _ sub

/-- The external grammar involved in Function.prototype.toString is
not a subgoal of any other syntax production or cover refinement. -/
theorem inside (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs)
    (internal : external nt = false) : ∀ x ∈ xs, Internal x := by
  obtain ⟨_,m,p⟩ := layout syn h
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  simp only [eq,internal,Bool.false_or] at cert
  exact allowed p (List.all_eq_true.mp cert _ m)

/-- An actual disagreement in child labels or widths on a common
grammar production target, input interval and lookahead suffix. -/
def Diverges (c : Config) (whole : Stream) (nt : NT) :=
  ∃ env ts rest xs ys,
    Interval whole (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧
    ¬ (xs.map tag = ys.map tag ∧ xs.map width = ys.map width)

def Alternative (c : Config) (whole : Stream) :=
  ∃ nt, syntactic nt = true ∧ external nt = false ∧ Diverges c whole nt

private theorem forest (xs ys : List Node)
    (ih : ∀ x ∈ xs, ∀ {rest y}, Internal x → Produced c x rest → Produced c y rest →
      Interval whole (x.span ++ rest) → tag x = tag y → x.span = y.span → x = y)
    (internal : ∀ x ∈ xs, Internal x)
    (hx : Supplied c xs rest) (hy : Supplied c ys rest)
    (region : Interval whole (xs.flatMap Node.span ++ rest))
    (types : xs.map tag = ys.map tag) (widths : xs.map width = ys.map width)
    (span : xs.flatMap Node.span = ys.flatMap Node.span) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs tail =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,types⟩ := List.cons.inj types
      obtain ⟨len,widths⟩ := List.cons.inj widths
      rw [List.flatMap_cons,List.flatMap_cons] at span
      rw [List.flatMap_cons,List.append_assoc] at region
      obtain ⟨left,right⟩ := List.append_inj span len
      have yhead := hy.head
      rw [←right] at yhead
      have eq := ih x (.head _) (internal x (.head _)) hx.head yhead region head left
      rw [eq,tail ys (fun v m => ih _ (.tail _ m)) (fun v m => internal _ (.tail _ m))
        hx.tail hy.tail region.right types widths right]

private theorem equal (none : ¬Alternative c w) (internal : Internal x)
    (a : Produced c x rest) (b : Produced c y rest)
    (region : Interval w (x.span ++ rest)) (types : tag x = tag y) (span : x.span = y.span) :
    x = y := by
  induction x using Supplemental.childrenInduction generalizing y rest with
  | step x ih =>
    cases a <;> cases b <;> try contradiction
    case word.word => exact congrArg Node.terminal span
    case token.token nt t valid p nu s _ q =>
      have same : t = s := (List.cons.inj span).1
      cases same
      cases Tag.token.inj types
      rw [Ecma262.Grammar.Parse.forest_eq p,Ecma262.Grammar.Parse.forest_eq q,tokenUnique c valid _ p q]
    case call.call nt env ts xs syn p nu env' ts' ys _ q =>
      obtain ⟨rfl,rfl⟩ := Tag.call.inj types
      change ts = ts' at span
      subst ts'
      have agree : xs.map tag = ys.map tag ∧ xs.map width = ys.map width :=
        Classical.byContradiction fun ne => none ⟨_,syn,internal,_,_,_,_,_,region,p,q,ne⟩
      exact congrArg (Node.production _ _ _)
        (forest _ _ ih (inside syn p internal) (p.children syn) (q.children syn)
          (by rw [p.span];exact region) agree.1 agree.2 (p.span.trans q.span.symm))


theorem stable (none : ¬Alternative c w) (syn : syntactic nt = true)
    (internal : external nt = false) : Stable c w nt args := by
  intro ρ ts rest region d e
  obtain ⟨_,_,h,p,a⟩ := Ecma262.Runtime.SourceAgreement.Localization.derivation_projects syn d
  obtain ⟨_,_,k,q,b⟩ := Ecma262.Runtime.SourceAgreement.Localization.derivation_projects syn e
  cases List.append_cancel_right (h.symm.trans k)
  have eq := equal none (internal := by exact internal) a b (h ▸ region) rfl rfl
  rw [p,q,eq]

theorem alternative (h : Ambiguous entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      Alternative (entry.config f) tokens := by
  obtain ⟨_,_,tokens,_,lex,bad,parsed⟩ := ambiguity h
  refine ⟨_,_,_,_,lex,parsed,?_⟩
  apply Classical.byContradiction
  intro none
  rcases bad with ⟨p,q,_,_,ne⟩ | other
  · have same : Stable (entry.config f) tokens entry.goal [] := stable none
      (by cases entry <;> rfl) (by cases entry <;> rfl)
    exact ne ((Tail.unique (Stable.tail same) ⟨[],[],by simp⟩) p q)
  · obtain ⟨nt,_,op,_,_,_,region,p,q,ne⟩ := other.operand
    exact ne (stable (nt := nt) none (by cases op <;> rfl) (by cases op <;> rfl) region p q)

end Ecma262.Runtime.SourceAgreement.Localization.Reachable
