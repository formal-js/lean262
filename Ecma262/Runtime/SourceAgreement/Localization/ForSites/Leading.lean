module

public import Ecma262.Runtime.SourceAgreement.Localization.ForSites.Await

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.ForSites
open Grammar Categories Nesting Layouts Chains

def letWord := [108,101,116]
def usingWord := [117,115,105,110,103]
def varWord := [118,97,114]
def constWord := [99,111,110,115,116]

/-- None of these tokens can start an expression. -/
def banned (k : Categories.Kind) : Bool :=
  k == .exact varWord || k == .exact constWord || k == .exact [59]

def near (word : Word) : Bool := word == letWord || word == usingWord

def follows (k : Categories.Kind) : Bool :=
  binding k || k == .exact [123]

def units := Operators.audience.erase .ClassTail ++
  [.Expression,.AssignmentExpression,.ConditionalExpression,.ArrowFunction,.ArrowParameters,
    .AsyncArrowFunction,.YieldExpression,.AssignmentOperator]

def punct := [NT.Arguments,.OptionalChain,.MultiplicativeOperator,.AssignmentOperator,
  .TemplateLiteral,.SubstitutionTemplate]

def plain : List Atom → Bool
  | [] => true
  | .word w :: _ => !(follows (Operators.identify w))
  | .token nt _ :: _ => (possibilities nt).all (!follows ·)
  | .call nt _ :: _ => punct.contains nt
  | _ => false

def clean (strong : Bool) (k : Categories.Kind) : Bool :=
  !banned k && (!strong || !follows k)

def valid (nt : NT) : List Atom → Bool
  | .word w :: _ => !near w && clean (punct.contains nt) (Operators.identify w)
  | .token child _ :: _ => (possibilities child).all fun k =>
      k != .ordinary && clean (punct.contains nt) k
  | .call child _ :: tail =>
      units.contains child && (!punct.contains nt || punct.contains child) &&
      (punct.contains child || plain tail)
  | _ => false

def ok (c : Config) (nt : NT) := LexicalAudit.syntactic nt &&
  (nt == .Identifier || (rows c nt).all (valid nt))


set_option smartUnfolding false in
set_option maxRecDepth 16000 in
private theorem leadingCheck (c : Config) : units.all (ok c) := by rfl

def Second : Stream → Prop
  | [] => True
  | t :: _ => follows (Operators.identify (spellingOf t)) = false

def Leading (nt : NT) (ts : Stream) :=
  ∃ t more, ts = t :: more ∧ clean (punct.contains nt) (Operators.identify (spellingOf t)) ∧
    (near (spellingOf t) → Second more)

def Smaller (c : Config) (xs : List Node) :=
  ∀ {child env ts rest sub}, Node.production child ts env sub ∈ xs →
    Licensed c child env ts rest sub → child ∈ units → Leading child ts

theorem punctUnit : punct.all (units.contains ·) := by rfl

theorem firstPunct (f : Fits c env row xs) (sup : Supplied c xs rest)
    (ok : plain row) (ih : Smaller c xs) : Second (xs.flatMap Node.span) := by
  cases f with
  | done => trivial
  | word => exact (Bool.not_eq_true' _).mp ok
  | token =>
    cases sup.head with
    | token cat parsed =>
      exact (Bool.not_eq_true' _).mp (List.all_eq_true.mp ok _ (Operators.label cat parsed))
  | call _ lic _ =>
    have mem := List.contains_iff_mem.mp ok
    obtain ⟨t,_,rfl,k,_⟩ := ih (.head _) lic
      (List.contains_iff_mem.mp (List.all_eq_true.mp punctUnit _ mem))
    exact (Bool.not_eq_true' _).mp
      ((Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).2).resolve_left (by
        rw [show punct.contains _ = true from ok];decide))

theorem clean.weaken (k : clean b cat) (h : !a || b) : clean a cat := by
  cases a <;> cases b <;> first | exact k | exact False.elim (by contradiction) | skip
  simpa [clean] using (Bool.and_eq_true_iff.mp k).1

theorem nearId (p : near word) : Operators.identify word = .ordinary := by
  rcases Bool.or_eq_true_iff.mp p with h|h <;> cases beq_iff_eq.mp h <;> rfl

private theorem rowLeading (f : Fits c env row xs) (sup : Supplied c xs rest)
    (ok : valid nt row) (ih : Smaller c xs) : Leading nt (xs.flatMap Node.span) := by
  cases f with
  | done => contradiction
  | word t _ =>
    obtain ⟨no,clean⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨t,_,rfl,clean,fun p => (Bool.noConfusion (((Bool.not_eq_true' _).mp no).symm.trans p))⟩
  | token =>
    cases sup.head with
    | token cat parsed =>
      obtain ⟨no,k⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (Operators.label cat parsed))
      exact ⟨_,_,rfl,k,fun p => (bne_iff_ne.mp no (nearId p)).elim⟩
  | call _ lic g =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨inside,strict⟩ := Bool.and_eq_true_iff.mp head
    obtain ⟨t,more,rfl,k,next⟩ := ih (.head _) lic (List.contains_iff_mem.mp inside)
    refine ⟨t,_,rfl,clean.weaken k strict,fun p => ?_⟩
    cases more with
    | cons => exact next p
    | nil =>
      have h := (Bool.or_eq_true_iff.mp tail).resolve_left (by
        intro y
        rw [clean,y,nearId p] at k;contradiction)
      exact firstPunct g sup.tail h (fun m => ih (List.mem_cons_of_mem _ m))

theorem leading (p : Licensed c nt env ts rest xs) (mem : nt ∈ units) : Leading nt ts := by
  obtain ⟨syn,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (leadingCheck c) _ mem)
  rcases Bool.or_eq_true_iff.mp test with ident|all
  · cases beq_iff_eq.mp ident
    obtain ⟨t,rfl,k⟩ := iden p
    exact ⟨t,_,rfl,by rw [k];rfl,fun _ => trivial⟩
  obtain ⟨_,m,h⟩ := layout syn p
  rw [←p.span]
  apply rowLeading h (p.children syn) (List.all_eq_true.mp all _ m)
  intro child env part suffix sub member lic inside
  exact leading lic inside
termination_by sizeOf xs
decreasing_by
  have smaller := List.sizeOf_lt_of_mem member
  simp only [Node.production.sizeOf_spec] at smaller
  omega

end Ecma262.Runtime.SourceAgreement.Localization.ForSites
