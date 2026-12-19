module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Tail

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites.NoIn
open Grammar Categories Nesting Layouts Chains
open Operators (identify tokenInfo)

/-- In the Annex B for-in initializer, a top-level `in` is permitted as a
property name and inside the middle operand of a conditional expression.
Only an unguarded occurrence terminates the initializer. -/
def shift : Categories.Kind → Int
  | .exact [63] => 1
  | .exact [58] => -1
  | _ => 0

def dot : Categories.Kind → Bool
  | .exact [46] | .exact [63,46] => true
  | _ => false

def inside : NT → Bool
  | .Expression | .Initializer | .AssignmentExpression | .ConditionalExpression | .YieldExpression
  | .ArrowFunction | .AsyncArrowFunction | .ConciseBody | .AsyncConciseBody | .ExpressionBody
  | .ShortCircuitExpression | .CoalesceExpression | .CoalesceExpressionHead
  | .LogicalORExpression | .LogicalANDExpression | .BitwiseORExpression
  | .BitwiseXORExpression | .BitwiseANDExpression | .EqualityExpression | .RelationalExpression => true
  | _ => false

def domain := Operators.audience ++ layer ++ [.Initializer,.AssignmentOperator,
  .AsyncArrowBindingIdentifier,.ConciseBody,.AsyncConciseBody,.ExpressionBody]

def gate (nt : NT) (r : Rule) := inside nt && r.conditions.contains (.In,true)

def carry (parent child : NT) (args : List Argument) (q : Int) :=
  !inside child || decide (0 < q) || (inside parent &&
    (args == Operators.Select.args || args == [.pass .In] || args == [.pass .In,.pass .Await] ||
      args == [.pass .In,.off .Await] || args == [.pass .In,.on .Await] ||
      args == [.pass .In,.off .Yield,.pass .Await] || args == [.pass .In,.on .Yield,.pass .Await]))

def safe (prev protectedIn : Bool) (k : Categories.Kind) :=
  prev || protectedIn || k != .exact [105,110]

def allows (nt : NT) (protectedIn : Bool) (d q : Int) (prev : Bool) : List Atom → Bool
  | [] => d == 0 && q == 0 && !prev
  | a :: row =>
    if d = 0 then match a with
      | .word word =>
        let k := identify word
        safe prev (protectedIn && q == 0) k && allows nt protectedIn (physical word).1 (q + shift k) (dot k) row
      | .token child _ =>
        (possibilities child).all (fun k => safe prev (protectedIn && q == 0) k && shift k == 0 && !dot k) &&
          allows nt protectedIn (lexical child).1 q false row
      | .call child args =>
        domain.contains child && decide (0 ≤ q) && (carry nt child args q || protectedIn) &&
          allows nt protectedIn 0 q false row
      | _ => false
    else decide (0 < d) && allows nt protectedIn (d + (symbol a).1) q prev row

def checks (c : Config) (nt : NT) :=
  LexicalAudit.syntactic nt && delta nt == 0 && (nt == .Identifier ||
    (productions c nt).all fun r => (forms r.rhs).all fun row =>
      allows nt (gate nt r) 0 0 false row && allows nt (gate nt r) 0 0 true row)


set_option smartUnfolding false in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem verified (c : Config) : domain.all (checks c) := by rfl

def Valid (nt : NT) (env : Env) (base : Int) :=
  0 ≤ base ∧ (inside nt → env .In = false ∨ 0 < base)

theorem carried {child : NT} (p : Valid nt env base) (g : prot = true → 0 < base) (n : 0 ≤ q)
    (yes : carry nt child args q || prot) : Valid child (bindArgs c env args) (base + q) := by
  obtain ⟨lo,h⟩ := p
  refine ⟨by omega,fun active => ?_⟩
  rcases Bool.or_eq_true_iff.mp yes with pass|gate
  · unfold carry at pass
    rw [active] at pass
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq] at pass
    rcases pass with pos|⟨tracked,eq⟩
    · right;omega
    rcases h tracked with off|positive
    · left
      rcases eq with (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> exact off
    · right;omega
  · have := g gate
    right;omega

def walk (d m : Int) (prev : Bool) : Stream → Option (Int × Bool)
  | [] => some (m,prev)
  | t :: ts =>
    let k := identify (spellingOf t)
    if d = 0 then
      if safe prev (m != 0) k then walk (stamp t).1 (m + shift k) (dot k) ts else none
    else walk (d + (stamp t).1) m prev ts

theorem append (d m prev) (xs ys : Stream) : walk d m prev (xs ++ ys) =
    (walk d m prev xs).bind (fun v => walk (d+depth xs) v.1 v.2 ys) := by
  induction xs generalizing d m prev with
  | nil => simp [walk,depth]
  | cons t xs ih =>
    simp only [List.cons_append,walk,cons,←Int.add_assoc]
    by_cases h : d = 0
    · simp only [h,ite_true,Int.zero_add]
      split <;> first | rfl | exact ih _ _ _
    · simp only [ite_eq_right h]; exact ih _ _ _

theorem hidden (m prev) (above : 0 < d) (inside : Enclosure.Nonnegative ts) :
    walk d m prev ts = some (m,prev) := by
  have walk' (q : Int) (ys : Stream)
      (h : ∀ a t b, ys = a ++ t :: b → 0 < q + depth a) :
      walk q m prev ys = some (m,prev) := by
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

theorem pass {base q : Int} (g : prot = true → 0 < base) (ok : safe prev (prot && q == 0) k) :
    safe prev (base + q != 0) k = true := by
  unfold safe at ok ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok ⊢
  rcases ok with (a|⟨h,rfl⟩)|b
  · exact .inl (.inl a)
  · exact .inl (.inr (by have := g h;omega))
  · exact .inr b

private def Descend (c : Config) (xs : List Node) :=
  ∀ {child env ts rest sub}, Node.production child ts env sub ∈ xs →
    Licensed c child env ts rest sub → child ∈ domain →
      ∀ base prev, Valid child env base → walk 0 base prev ts = some (base,false)

private theorem Descend.tail (p : Descend c (x :: xs)) : Descend c xs :=
  fun m => p (List.mem_cons_of_mem _ m)

private theorem project (h : Fits c env slots xs) (sup : Supplied c xs rest)
    (ok : allows nt prot d q prev slots = true) (ctx : Valid nt env base)
    (g : prot = true → 0 < base) (childOK : Descend c xs) :
    walk d (base + q) prev (xs.flatMap Node.span) = some (base,false) := by
  induction h generalizing d q prev rest with
  | done =>
    obtain ⟨he,pr⟩ := Bool.and_eq_true_iff.mp ok
    rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp he).2,Int.add_zero,(Bool.not_eq_true' _).mp pr]
    rfl
  | word t _ ih =>
    rw [List.flatMap_cons,Node.span,List.singleton_append,walk]
    rw [allows] at ok
    split at ok
    · subst d
      obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp ok
      rw [spellingOf,ite_eq_left rfl,ite_eq_left (pass g ok),Int.add_assoc]
      exact ih sup.tail tail childOK.tail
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
        obtain ⟨test,tail⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨both,off⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ k)
        obtain ⟨yes,zero⟩ := Bool.and_eq_true_iff.mp both
        rw [ite_eq_left rfl,ite_eq_left (pass g yes),beq_iff_eq.mp zero,Int.add_zero,
          (Bool.not_eq_true' _).mp off]
        exact ih sup.tail tail childOK.tail
      · rename_i nz
        rw [ite_eq_right nz]
        exact ih sup.tail (Bool.and_eq_true_iff.mp ok).2 childOK.tail
  | @call child _ ts _ _ _ _ syn lic _ ih =>
    rw [List.flatMap_cons,Node.span,append]
    rw [allows] at ok
    split at ok
    · subst d
      obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨both,transfer⟩ := Bool.and_eq_true_iff.mp front
      obtain ⟨mem,above⟩ := Bool.and_eq_true_iff.mp both
      have member := List.contains_iff_mem.mp mem
      have piece := childOK (.head _) lic member (base+q) prev
        (carried ctx g (of_decide_eq_true above) transfer)
      have checked := List.all_eq_true.mp (verified c) _ member
      have zero := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
      rw [piece,(summary lic syn).balance,zero,Int.zero_add]
      exact ih sup.tail tail childOK.tail
    · obtain ⟨above,tail⟩ := Bool.and_eq_true_iff.mp ok
      rw [hidden _ _ (of_decide_eq_true above) (Enclosure.nonnegative syn lic),
        (summary lic syn).balance]
      exact ih sup.tail tail childOK.tail

theorem contract (p : Licensed c nt env ts rest xs) (mem : nt ∈ domain)
    (base prev) (ctx : Valid nt env base) : walk 0 base prev ts = some (base,false) := by
  obtain ⟨act,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (verified c) _ mem)
  have syn := (Bool.and_eq_true_iff.mp act).1
  rcases Bool.or_eq_true_iff.mp right with ident|all
  · cases beq_iff_eq.mp ident
    obtain ⟨t,rfl,h⟩ := iden p
    rw [walk,h]
    simp [safe,shift,dot,walk]
  have row : ∃ slots prot, Fits c env slots xs ∧ allows nt prot 0 0 prev slots ∧
      (prot = true → 0 < base) := by
    obtain ⟨r,m,en,_,d,rfl⟩ := p
    obtain ⟨_,k,h⟩ := fits d (Bool.and_eq_true_iff.mp (LexicalAudit.syntax_rule syn m)).1
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ m) _ k)
    refine ⟨_,gate nt r,h,by cases prev <;> assumption,fun yes => ?_⟩
    obtain ⟨tracked,required⟩ := Bool.and_eq_true_iff.mp yes
    have active := en _ _ (List.contains_iff_mem.mp required)
    exact (ctx.2 tracked).resolve_left (by rw [active];decide)
  obtain ⟨_,_,f,test,g⟩ := row
  rw [←p.span]
  have available := project f (p.children syn) test ctx g
  rw [Int.add_zero] at available
  apply available
  intro child env part suffix sub member lic inside base prev valid
  exact contract lic inside base prev valid
termination_by sizeOf xs
decreasing_by
  have smaller := List.sizeOf_lt_of_mem member
  simp only [Node.production.sizeOf_spec] at smaller
  omega

structure Clear (ts : Stream) : Prop where
  zero : depth ts = 0
  done : walk 0 0 false ts = some (0,false)

theorem init (p : Licensed c .Initializer (bindArgs c env noIn) ts rest xs) : Clear ts :=
  ⟨(summary p rfl).balance,contract p (by decide) 0 false ⟨by decide,fun _ => .inl rfl⟩⟩

theorem lhs (p : Licensed c .LeftHandSideExpression env ts rest xs) : Clear ts :=
  ⟨(summary p rfl).balance,contract p (by decide) 0 false ⟨by decide,by intro h;contradiction⟩⟩

theorem Clear.stop (p : Clear ts) (h : spellingOf t = [105,110]) (more : Stream) :
    walk 0 0 false (ts ++ t :: more) = none := by
  rw [append,p.zero,p.done]
  change walk 0 0 false (t :: more) = none
  rw [walk,h]
  rfl

theorem Clear.unique (p : Clear ts) (q : Clear us)
    (a : spellingOf t = [105,110]) (b : spellingOf u = [105,110])
    (eq : ts ++ t :: rest = us ++ u :: tailY) : ts = us := by
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩|⟨extra,rfl,h⟩
  · cases extra with
    | nil => rw [List.append_nil]
    | cons => cases h;cases ((p.stop a _).symm.trans q.done)
  · cases extra with
    | nil => rw [List.append_nil]
    | cons => cases h;cases ((q.stop b _).symm.trans p.done)

end Ecma262.Runtime.SourceAgreement.Localization.ForSites.NoIn
