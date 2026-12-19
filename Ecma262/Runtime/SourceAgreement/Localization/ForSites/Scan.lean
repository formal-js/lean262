module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Header

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Categories Nesting Layouts Chains
open Operators (identify audience Aligned enabled carries active extendsContext tokenInfo)

/-- The extra class and generator states allow a name after a keyword.
After a property dot the same keyword spelling instead *finishes* an operand.
At delimiter depth zero a binding name following a finished operand marks a
boundary that no unary or left-hand-side expression can cross. -/
inductive Mode where
  | need | complete | property | generator | className | stuck
  deriving DecidableEq, Repr

def binding : Categories.Kind → Bool
  | .ordinary | .exact [97,119,97,105,116] | .exact [121,105,101,108,100] => true
  | _ => false

def interrupts : Categories.Kind → Bool
  | .exact [44] | .exact [59] | .exact [61] | .exact [61,62] | .exact [63]
  | .exact [42,61] | .exact [47,61] | .exact [37,61] | .exact [43,61] | .exact [45,61]
  | .exact [60,60,61] | .exact [62,62,61] | .exact [62,62,62,61] | .exact [38,61]
  | .exact [94,61] | .exact [124,61] | .exact [42,42,61] | .exact [38,38,61]
  | .exact [124,124,61] | .exact [63,63,61] => true
  | _ => false

def action (w : Bool) (m : Mode) (k : Categories.Kind) : Mode :=
  if m == .stuck || m == .complete && binding k || interrupts k then .stuck
  else if m == .property then .complete
  else match k with
  | .exact [99,108,97,115,115] => .className
  | .exact [42] => if m == .generator then .generator else .need
  | _ =>
    let source := if m == .need then Operators.Mode.need else .complete
    match (Operators.action w source k).1 with
    | .need => .need
    | .complete => .complete
    | .generator => .generator
    | .property => .property

def endMode (nt : NT) := if nt == .MultiplicativeOperator then Mode.need else .complete

def starts : NT → Mode → Bool
  | .Identifier,m => m != .complete && m != .stuck
  | .TemplateLiteral,m | .SubstitutionTemplate,m => m != .stuck
  | .BindingIdentifier,m => m == .generator || m == .className
  | .ClassTail,m | .ClassHeritage,m => m == .className || m == .complete
  | .OptionalChain,m | .MultiplicativeOperator,m => m == .complete
  | .Arguments,m => m == .complete || m == .property
  | _,m => m == .need

def allows (w : Bool) (parent : NT) (height : Int) (m : Mode) : List Atom → Bool
  | [] => height == 0 && m == endMode parent
  | a :: row =>
    if height = 0 then match a with
      | .word word => allows w parent (physical word).1 (action w m (identify word)) row
      | .token nt _ =>
        (possibilities nt).all (fun k => action w m k == .complete) &&
          allows w parent (lexical nt).1 .complete row
      | .call nt args =>
        audience.contains nt && starts nt m && carries w parent nt args &&
          allows w parent 0 (endMode nt) row
      | _ => false
    else decide (0 < height) && allows w parent (height + (symbol a).1) m row

def modes := [Mode.need,.complete,.property,.generator,.className,.stuck]

def checks (c : Config) (w : Bool) (nt : NT) :=
  nt == .Identifier || (nt == .CoverAwaitExpressionAndAwaitUsingDeclarationHead && !w) ||
    (productions c nt).all fun r => !(enabled w nt r) ||
      modes.all fun m => !(starts nt m) || (forms r.rhs).all (allows w nt 0 m)

set_option smartUnfolding false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2200000 in
private theorem verified (c : Config) (w : Bool) :
    audience.all (checks c w) = true := by cases w <;> rfl

theorem rowCheck (p : Licensed c nt env ts rest xs) (m : nt ∈ audience)
    (ctx : Operators.Aligned w nt env) (allowed : starts nt mode)
    (other : nt ≠ .Identifier) :
    ∃ slots, Fits c env slots xs ∧ allows w nt 0 mode slots = true := by
  have right := List.all_eq_true.mp (verified c w) _ m
  have syn := (active m).1
  have all := (Bool.or_eq_true_iff.mp right).resolve_left (by
    intro prior
    rcases Bool.or_eq_true_iff.mp prior with id|off
    · exact other (beq_iff_eq.mp id)
    · obtain ⟨e,k⟩ := Bool.and_eq_true_iff.mp off
      rw [ctx.1 (beq_iff_eq.mp e)] at k;contradiction)
  obtain ⟨r,mem,en,_,d,rfl⟩ := p
  have pass : enabled w nt r = true := by
    unfold enabled
    apply (Bool.not_eq_true' _).mpr
    apply Bool.eq_false_iff.mpr
    intro forbidden
    obtain ⟨tracked,flag⟩ := Bool.and_eq_true_iff.mp forbidden
    have arg := en _ _ (List.contains_iff_mem.mp flag)
    rw [ctx.2 tracked] at arg
    cases w <;> contradiction
  have good := List.all_eq_true.mp all r mem
  rw [pass,Bool.not_true,Bool.false_or] at good
  have present : mode ∈ modes := by cases mode <;> decide
  have body := List.all_eq_true.mp good _ present
  rw [allowed,Bool.not_true,Bool.false_or] at body
  obtain ⟨_,k,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn mem)).1
  exact ⟨_,h,List.all_eq_true.mp body _ k⟩

def walk (w : Bool) (d : Int) (m : Mode) : Stream → Mode
  | [] => m
  | t :: ts => walk w (d + (stamp t).1)
      (if d = 0 then action w m (identify (spellingOf t)) else m) ts

theorem append (w d m) (xs ys : Stream) :
    walk w d m (xs ++ ys) = walk w (d + depth xs) (walk w d m xs) ys := by
  induction xs generalizing d m with
  | nil => simp [depth,walk]
  | cons t xs ih => rw [List.cons_append,walk,ih,cons,Int.add_assoc,walk]

theorem stuck (w d ts) : walk w d .stuck ts = .stuck := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    rw [walk]
    have h : action w .stuck (identify (spellingOf t)) = .stuck := rfl
    simp [h,ih]

theorem hidden (w m) (above : 0 < d) (inside : Enclosure.Nonnegative ts) :
    walk w d m ts = m := by
  have walk' (q : Int) (ys : Stream)
      (h : ∀ a t b, ys = a ++ t :: b → 0 < q + depth a) :
      walk w q m ys = m := by
    induction ys generalizing q with
    | nil => rfl
    | cons t ys ih =>
      have nonzero : q ≠ 0 := by
        have hit := h [] t ys rfl
        change 0 < q + 0 at hit
        omega
      rw [walk,ite_eq_right nonzero]
      apply ih
      intro a u b e
      have hit := h (t :: a) u b (by rw [e];rfl)
      rw [cons,←Int.add_assoc] at hit
      exact hit
  apply walk'
  intro a t b e
  have check := inside a t b e
  omega

private def Descend (c : Config) (w : Bool) (xs : List Node) :=
  ∀ {child env ts rest sub}, Node.production child ts env sub ∈ xs →
    Licensed c child env ts rest sub → child ∈ audience → Operators.Aligned w child env →
      ∀ m, starts child m → walk w 0 m ts = endMode child

private theorem Descend.tail (p : Descend c w (x :: xs)) : Descend c w xs :=
  fun m => p (List.mem_cons_of_mem _ m)

private theorem project (h : Fits c env slots xs) (sup : Supplied c xs rest)
    (ok : allows w nt d m slots = true) (ctx : Operators.Aligned w nt env)
    (childOK : Descend c w xs) :
    walk w d m (xs.flatMap Node.span) = endMode nt := by
  induction h generalizing d m rest with
  | done => exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  | word t _ ih =>
    rw [List.flatMap_cons,Node.span,List.singleton_append,walk]
    rw [allows] at ok
    split at ok
    · subst d
      rw [ite_eq_left rfl,Int.zero_add]
      exact ih sup.tail ok childOK.tail
    · rename_i nz
      rw [ite_eq_right nz]
      exact ih sup.tail (Bool.and_eq_true_iff.mp ok).2 childOK.tail
  | @token _ _ child _ t _ _ ih =>
    rw [List.flatMap_cons,Node.span,List.singleton_append,walk]
    cases sup.head with
    | token cat parsed =>
      obtain ⟨value,k⟩ := tokenInfo cat parsed
      rw [value]
      rw [allows] at ok
      split at ok
      · subst d
        obtain ⟨pass,tail⟩ := Bool.and_eq_true_iff.mp ok
        rw [ite_eq_left rfl,Int.zero_add,beq_iff_eq.mp (List.all_eq_true.mp pass _ k)]
        exact ih sup.tail tail childOK.tail
      · rename_i nz
        rw [ite_eq_right nz]
        exact ih sup.tail (Bool.and_eq_true_iff.mp ok).2 childOK.tail
  | @call child _ ts _ _ _ _ syn lic _ ih =>
    rw [List.flatMap_cons,Node.span,append]
    rw [allows] at ok
    split at ok
    · subst d
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨mem,entry⟩,pass⟩,tail⟩ := ok
      have member := List.contains_iff_mem.mp mem
      have piece := childOK (.head _) lic member (extendsContext ctx pass) m entry
      rw [piece,(summary lic syn).balance,(active member).2,Int.zero_add]
      exact ih sup.tail tail childOK.tail
    · obtain ⟨above,tail⟩ := Bool.and_eq_true_iff.mp ok
      rw [hidden w m (of_decide_eq_true above) (Enclosure.nonnegative syn lic),
        (summary lic syn).balance]
      exact ih sup.tail tail childOK.tail

theorem iden (p : Licensed c .Identifier env ts rest xs) :
    ∃ t, ts = [t] ∧ identify (spellingOf t) = .ordinary := by
  obtain ⟨t,rfl,e⟩ := Categories.identifier p
  refine ⟨t,rfl,?_⟩
  change kind (spellingOf t) = .ordinary at e
  unfold identify
  split
  · rename_i word
    rcases word with h|h|h <;> rw [h] at e <;> contradiction
  · exact e

theorem contract (p : Licensed c nt env ts rest xs) (mem : nt ∈ audience)
    (ctx : Operators.Aligned w nt env) (start : starts nt m) :
    walk w 0 m ts = endMode nt := by
  by_cases ident : nt = .Identifier
  · subst nt
    obtain ⟨t,rfl,h⟩ := iden p
    rw [walk,h]
    cases m <;> first | rfl | contradiction
  obtain ⟨_,h,ok⟩ := rowCheck p mem ctx start ident
  rw [←p.span]
  apply project h (p.children (active mem).1) ok ctx
  intro child env part suffix sub member lic inside pass init base
  exact contract lic inside pass base
termination_by sizeOf xs
decreasing_by
  have smaller := List.sizeOf_lt_of_mem member
  simp only [Node.production.sizeOf_spec] at smaller
  omega

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
