module

public import Ecma262.Runtime.SourceAgreement.Localization.Boundaries

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization
open Grammar LexicalAudit

/-- Immediate children of a syntactic production, retaining its parameter
values and lexical-token categories. -/
inductive Tag
  | word
  | token (nt : NT)
  | call (nt : NT) (env : Env)

def tag : Node → Tag
  | .terminal _ => .word
  | .token nt .. => .token nt
  | .production nt _ env _ => .call nt env

def width (x : Node) := x.span.length

/-- The original right-hand side, with its enabling conditions, final
span condition, and exact suffix for lookahead. -/
def Licensed (c : Config) (nt : NT) (env : Env) (ts rest : Stream) (children : List Node) : Prop :=
  ∃ r ∈ productions c nt, (∀ p b, (p,b) ∈ r.conditions → env p = b) ∧
    r.check.holds c (spelling ts) ∧
    ∃ d : Derivation c (productions c) env r.rhs (ts ++ rest) rest, d.forest = children

theorem Licensed.span (h : Licensed c nt env ts rest xs) : xs.flatMap Node.span = ts := by
  obtain ⟨_,_,_,_,d,rfl⟩ := h
  exact List.append_cancel_right d.forest_span

def TokenCategory (nt : NT) := nt ∈ [NT.IdentifierName,.PrivateIdentifier,.NumericLiteral,
  .StringLiteral,.RegularExpressionLiteral,.BooleanLiteral,.NullLiteral,.TemplateHead,
  .TemplateMiddle,.TemplateTail,.NoSubstitutionTemplate]

inductive Produced (c : Config) : Node → Stream → Prop
  | word : Produced c (.terminal [t]) rest
  | token (valid : TokenCategory nt) (d : Parse c nt [] (input t.text)) :
      Produced c (.token nt t d.forest) rest
  | call (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs) :
      Produced c (.production nt ts env xs) rest

/-- All siblings to the right are part of the suffix supplied to
the current child. -/
def Supplied (c : Config) (xs : List Node) (rest : Stream) :=
  ∀ before x after, xs = before ++ x :: after →
    Produced c x (after.flatMap Node.span ++ rest)

theorem Supplied.cons (a : Produced c x (xs.flatMap Node.span ++ rest))
    (b : Supplied c xs rest) : Supplied c (x :: xs) rest := by
  intro before y after h
  cases before with
  | nil => cases h;exact a
  | cons _ before => exact b before y after (List.cons.inj h).2

theorem Supplied.head (a : Supplied c (x :: xs) rest) :
    Produced c x (xs.flatMap Node.span ++ rest) := a [] x xs rfl

theorem Supplied.tail (a : Supplied c (x :: xs) rest) : Supplied c xs rest :=
  fun before y after h => a (x :: before) y after (by simp [h])

private def plain : Atom → Bool
  | .token _ args => args.isEmpty
  | .opt a => plain a
  | _ => true

private def verify (c : Config) :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      (productions c (NT.ofNat i)).all fun r => r.rhs.all plain

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked (c : Config) : verify c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

private theorem rule (syn : syntactic nt = true) (mem : r ∈ productions c nt) :
    r.rhs.all plain = true := by
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have cert := List.all_eq_true.mp (checked c) _ index
  have eq : NT.ofNat nt.ctorIdx = nt := by cases nt <;> rfl
  rw [eq] at cert
  exact List.all_eq_true.mp cert _ mem

private theorem token (d : Derivation c (productions c) env [.call nt []] ts []) :
    ∃ p : Parse c nt [] ts, p.forest = d.forest := by
  cases d with
  | call mem enabled sub check next =>
    cases next
    exact ⟨.call mem enabled sub check .done,rfl⟩

private theorem supplied (d : Derivation c (productions c) ρ body ts rest)
    (syn : body.all syntaxAtoms = true) (ok : body.all plain = true) :
    Supplied c d.forest rest := by
  induction d with
  | done => intro bs x as h;simp [Derivation.forest] at h
  | chars | char => simp [syntaxAtoms] at syn
  | noLT _ _ ih | look _ _ ih | skip _ ih =>
    exact ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp ok).2
  | take _ ih => exact ih syn ok
  | word _ _ ih =>
    exact .cons .word (ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp ok).2)
  | @token env nt args _ _ _ _ sub _ _ ih =>
    have none : args = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
    subst args
    obtain ⟨p,h⟩ := token sub
    have category : TokenCategory nt := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp syn).1
    apply Supplied.cons _ (ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp ok).2)
    rw [←h];exact .token category p
  | call mem enabled sub check next _ ih =>
    apply Supplied.cons _ (ih (Bool.and_eq_true_iff.mp syn).2 (Bool.and_eq_true_iff.mp ok).2)
    rw [next.forest_span]
    exact .call (Bool.and_eq_true_iff.mp syn).1 ⟨_,mem,enabled,check,sub,rfl⟩

theorem Licensed.children (syn : syntactic nt = true) (h : Licensed c nt env ts rest xs) :
    Supplied c xs rest := by
  obtain ⟨_,mem,_,_,d,rfl⟩ := h
  exact supplied d (Bool.and_eq_true_iff.mp (syntax_rule syn mem)).1 (rule syn mem)


/-- Only lexical goals actually entered by syntactic rules count. -/
def LexicalFork (c : Config) (whole : Stream) :=
  ∃ t ∈ whole, ∃ nt, TokenCategory nt ∧ Fork c nt [] (input t.text)

/-- Two immediate rule expansions on the very same interval and suffix,
with identical nonterminal, parameters, and configuration. -/
def Divergence (c : Config) (whole : Stream) (diff : List Node → List Node → Prop) :=
  ∃ nt, syntactic nt = true ∧ ∃ env ts rest xs ys,
    Interval whole (ts ++ rest) ∧
    Licensed c nt env ts rest xs ∧ Licensed c nt env ts rest ys ∧ diff xs ys

/-- A different sequence of immediate syntactic symbols. -/
def Choice (c : Config) (whole : Stream) :=
  Divergence c whole fun xs ys => xs.map tag ≠ ys.map tag

/-- The symbols agree, but the lengths assigned to them differ. -/
def Boundary (c : Config) (whole : Stream) :=
  Divergence c whole fun xs ys => xs.map tag = ys.map tag ∧ xs.map width ≠ ys.map width

def LocalFork (c : Config) (whole : Stream) :=
  LexicalFork c whole ∨ Choice c whole ∨ Boundary c whole

private theorem equal_forest (xs ys : List Node)
    (ih : ∀ x ∈ xs, ∀ {rest y}, Produced c x rest → Produced c y rest →
      Interval whole (x.span ++ rest) → tag x = tag y → x.span = y.span → x = y)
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
      have eq := ih x (.head _) hx.head yhead region head left
      rw [eq,tail ys (fun v m => ih _ (.tail _ m)) hx.tail hy.tail region.right types widths right]

theorem equal (none : ¬LocalFork c whole) (a : Produced c x rest) (b : Produced c y rest)
    (region : Interval whole (x.span ++ rest)) (types : tag x = tag y) (span : x.span = y.span) :
    x = y := by
  induction x using Supplemental.childrenInduction generalizing y rest with
  | step x ih =>
    cases a <;> cases b <;> try contradiction
    case word.word => exact congrArg Node.terminal span
    case token.token nt t valid p nu s _ q =>
      have same : t = s := (List.cons.inj span).1
      cases same
      have symbols := Tag.token.inj types
      cases symbols
      have member : t ∈ whole := by
        obtain ⟨l,r,rfl⟩ := region
        simp [Node.span]
      have eq : root p = root q := by
        apply Classical.byContradiction
        exact fun h => none (.inl ⟨_,member,_,valid,p,q,h⟩)
      rw [Ecma262.Grammar.Parse.forest_eq p,Ecma262.Grammar.Parse.forest_eq q,eq]
    case call.call nt env ts xs syn p nu env' ts' ys _ q =>
      obtain ⟨rfl,rfl⟩ := Tag.call.inj types
      change ts = ts' at span
      subst ts'
      have tags : xs.map tag = ys.map tag := by
        apply Classical.byContradiction
        exact fun ne => none (.inr (.inl ⟨_,syn,_,_,_,_,_,region,p,q,ne⟩))
      have widths : xs.map width = ys.map width := by
        apply Classical.byContradiction
        exact fun ne => none (.inr (.inr ⟨_,syn,_,_,_,_,_,region,p,q,tags,ne⟩))
      exact congrArg (Node.production _ _ _)
        (equal_forest _ _ ih (p.children syn) (q.children syn)
          (by rw [p.span]; exact region) tags widths (p.span.trans q.span.symm))



theorem derivation_projects (syn : syntactic nt = true)
    (d : Derivation c (productions c) ρ [.call nt args] ts rest) :
    ∃ part xs, ts = part ++ rest ∧ d.forest = [.production nt part (bindArgs c ρ args) xs] ∧
      Produced c (.production nt part (bindArgs c ρ args) xs) rest := by
  cases d with
  | call mem enabled sub check done =>
    cases done
    exact ⟨_,_,rfl,rfl,.call syn ⟨_,mem,enabled,check,sub,rfl⟩⟩

theorem LocalFork.stable (none : ¬LocalFork c whole) (syn : syntactic nt = true) :
    Stable c whole nt args := by
  intro ρ ts rest region d e
  obtain ⟨x,xs,h,p,a⟩ := derivation_projects syn d
  obtain ⟨y,ys,k,q,b⟩ := derivation_projects syn e
  cases List.append_cancel_right (h.symm.trans k)
  have eq := equal none a b (h ▸ region) rfl rfl
  rw [p,q,eq]

theorem Fork.local (fork : Fork c nt args ts) (syn : syntactic nt = true)
    (region : Interval whole ts) : LocalFork c whole := by
  apply Classical.byContradiction
  intro none
  exact fork_iff.mp fork (Tail.unique (Stable.tail (LocalFork.stable none syn)) region)

theorem OperandFork.local (fork : OperandFork c whole) : LocalFork c whole := by
  obtain ⟨nt,_,op,_,_,_,region,d,e,ne⟩ := fork
  have syn : syntactic nt = true := by cases op <;> rfl
  exact Classical.byContradiction fun h => ne (LocalFork.stable h syn region d e)

theorem ambiguity_local (h : Ambiguous entry f src) :
    ∃ gs original tokens marks,
      ASI.Lexed (entry.config f) entry.goal [] [] true [] gs src original marks ∧
      (∃ p : Parse (entry.config f) entry.goal [] tokens,
        ASI.Steps (entry.config f) entry.goal [] [] original tokens marks (ASI.roles .other p)) ∧
      LocalFork (entry.config f) tokens := by
  obtain ⟨_,_,_,_,lex,bad,goal⟩ := ambiguity h
  refine ⟨_,_,_,_,lex,goal,?_⟩
  rcases bad with ⟨p,q,_,_,ne⟩|supp
  · exact Fork.local ⟨p,q,ne⟩ (by cases entry <;> rfl) ⟨[],[],by simp⟩
  · exact supp.operand.local

end Ecma262.Runtime.SourceAgreement.Localization
