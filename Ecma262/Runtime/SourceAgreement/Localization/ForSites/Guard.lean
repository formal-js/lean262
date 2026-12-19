module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Leading

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Categories Nesting Layouts Chains

/-- An expression with Await enabled cannot begin with an entire
AwaitUsingDeclaration head immediately followed by a binding name. -/
def Guard (ts : Stream) :=
  ∀ hd t more, ts = hd ++ t :: more → (∃ u us, hd = u :: us ∧ spellingOf u = awaitWord) →
    Complete true hd → Name t → False

def Break (t : Token) := interrupts (Operators.identify (spellingOf t)) = true

theorem Break.notName (h : Break t) : ¬ Name t := by
  unfold Break at h
  unfold Name
  generalize Operators.identify _ = k at *
  unfold binding
  split <;> first | contradiction | decide

theorem Guard.extend (p : Guard ts) (d : depth ts = 0)
    (b : Break op) (tail : Stream) : Guard (ts ++ op :: tail) := by
  intro hd t more eq e ok name
  rcases List.append_eq_append_iff.mp eq with ⟨extra,rfl,h⟩|⟨extra,rfl,h⟩
  · cases extra with
    | nil => cases h;exact b.notName name
    | cons =>
      cases h
      have k := ok.final
      have stop (m : Mode) : action true m (Operators.identify (spellingOf op)) = .stuck := by
        unfold Break at b
        simp [action,b]
      rw [append,d,Int.zero_add,walk,ite_eq_left rfl,stop,stuck] at k
      contradiction
  · cases extra with
    | nil => cases h;exact b.notName name
    | cons =>
      cases h
      exact p _ _ _ rfl e ok name

theorem Guard.ofGood (ok : walk true 0 .need ts ≠ .stuck) : Guard ts :=
  fun _ _ _ _ _ h n => ok (by rw [‹ts = _›];exact h.stop n _)

theorem Guard.firstWord (w : spellingOf t ≠ awaitWord) : Guard (t :: tail) := by
  rintro _ _ _ eq ⟨_,_,rfl,h⟩ _ _
  cases eq
  contradiction

def layer := [NT.Expression,.AssignmentExpression,.ConditionalExpression,.ArrowFunction,
  .ArrowParameters,.AsyncArrowFunction,.YieldExpression]

def after : List Atom → Bool
  | [] => true
  | .word word :: _ => interrupts (Operators.identify word)
  | .call .AssignmentOperator _ :: _ => true
  | _ => false

def guardRow : List Atom → Bool
  | .word w :: _ => w != awaitWord
  | .call nt args :: tail =>
    (layer.contains nt || [NT.ShortCircuitExpression,.LeftHandSideExpression,
      .CoverCallExpressionAndAsyncArrowHead,.CoverParenthesizedExpressionAndArrowParameterList,
      .BindingIdentifier].contains nt) &&
      (args == Holes.args || args == Operators.Select.args || args == [.pass .In,.pass .Await]) &&
      after tail
  | _ => false

private theorem guardCheck (c : Config) :
    layer.all fun nt => LexicalAudit.syntactic nt && delta nt == 0 &&
      (rows c nt).all guardRow := by rfl

theorem assignBreak (p : Licensed c .AssignmentOperator env ts rest xs) :
    ∃ t, ts = [t] ∧ Break t := by
  let check : List Atom → Bool := fun
    | [.word w] => interrupts (Operators.identify w)
    | _ => false
  have good : (rows c .AssignmentOperator).all check := by rfl
  obtain ⟨_,m,f⟩ := layout rfl p
  have k := List.all_eq_true.mp good _ m
  unfold check at k
  split at k
  · obtain ⟨t,_,rfl,w,g⟩ := Holes.stripWord f
    cases g
    exact ⟨t,p.span.symm,by rwa [Break,spellingOf,w]⟩
  · contradiction

theorem Guard.more (p : Guard ts) (d : depth ts = 0)
    (f : Fits c env row xs) (ok : after row) : Guard (ts ++ xs.flatMap Node.span) := by
  unfold after at ok
  split at ok
  · cases f;rw [List.flatMap_nil,List.append_nil];exact p
  · obtain ⟨t,_,rfl,w,g⟩ := Holes.stripWord f
    exact p.extend d (op := t) (by rwa [Break,spellingOf,w]) _
  · cases f with
    | call _ lic g =>
      obtain ⟨t,rfl,k⟩ := assignBreak lic
      exact p.extend d k _
  · contradiction

theorem guardLeaf (p : Licensed c nt env ts rest xs) (on : env .Await = true)
    (m : nt ∈ [NT.ShortCircuitExpression,.LeftHandSideExpression,
      .CoverCallExpressionAndAsyncArrowHead,.CoverParenthesizedExpressionAndArrowParameterList,
      .BindingIdentifier]) : Guard ts ∧ delta nt = 0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact ⟨Guard.ofGood (by rw [contract p (by decide) ⟨by intros;contradiction,fun _ => on⟩ (m := .need) rfl];decide),rfl⟩
  · exact ⟨Guard.ofGood (by rw [contract p (by decide) ⟨by intros;contradiction,fun _ => on⟩ (m := .need) rfl];decide),rfl⟩
  · exact ⟨Guard.ofGood (by rw [contract p (by decide) ⟨by intros;contradiction,fun _ => on⟩ (m := .need) rfl];decide),rfl⟩
  · exact ⟨Guard.ofGood (by rw [contract p (by decide) ⟨by intros;contradiction,fun _ => on⟩ (m := .need) rfl];decide),rfl⟩
  obtain ⟨_,rfl,_⟩ := name p
  refine ⟨?_,rfl⟩
  rintro _ _ _ eq ⟨_,_,rfl,h⟩ _ _
  have := congrArg List.length eq; simp at this

theorem guard (p : Licensed c nt env ts rest xs) (mem : nt ∈ layer)
    (on : env .Await = true) : Guard ts := by
  obtain ⟨active,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (guardCheck c) _ mem)
  obtain ⟨_,m,f⟩ := layout (Bool.and_eq_true_iff.mp active).1 p
  have test := List.all_eq_true.mp ok _ m
  rw [←p.span]
  cases f with
  | done | token => contradiction
  | word t _ => exact Guard.firstWord (t := t) (bne_iff_ne.mp test)
  | @call child args part _ _ _ _ syn lic g =>
    obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨inside,same⟩ := Bool.and_eq_true_iff.mp both
    have next : bindArgs c env args .Await = true := by
      simp only [Bool.or_eq_true,beq_iff_eq] at same
      rcases same with (rfl|rfl)|rfl <;> exact on
    rw [List.flatMap_cons,Node.span]
    have h : Guard part ∧ delta child = 0 := by
      rcases Bool.or_eq_true_iff.mp inside with nested|plain
      · have m' := List.contains_iff_mem.mp nested
        have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (guardCheck c) _ m')).1
        exact ⟨guard lic m' next,beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).2⟩
      exact guardLeaf lic next (List.contains_iff_mem.mp plain)
    exact h.1.more ((summary lic syn).balance.trans h.2) g last
termination_by sizeOf xs
decreasing_by subst xs; simp [Node.production.sizeOf_spec];omega

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
