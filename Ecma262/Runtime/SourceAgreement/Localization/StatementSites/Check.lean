module

public import Ecma262.Runtime.SourceAgreement.Localization.StatementSites.Balance

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites.Headers
open Grammar Layouts Nesting Categories Chains

def inputs : List (NT × Mode) :=
  ([NT.LeftHandSideExpression,.MemberExpression,.NewExpression,.CallExpression,.OptionalExpression,
    .PrimaryExpression,.SuperProperty,.MetaProperty,.NewTarget,.ImportMeta,.SuperCall,.ImportCall,
    .CoverCallExpressionAndAsyncArrowHead,.IdentifierReference,.Identifier,.Literal,
    .ArrayLiteral,.ObjectLiteral,.FunctionExpression,.GeneratorExpression,.ClassExpression,
    .AsyncFunctionExpression,.AsyncGeneratorExpression,.TemplateLiteral,.SubstitutionTemplate,
    .CoverParenthesizedExpressionAndArrowParameterList].map (·,Mode.operand)) ++
  ([NT.Identifier,.BindingIdentifier,.ClassTail,.ClassHeritage,.Arguments,.TemplateLiteral,
    .SubstitutionTemplate,.OptionalChain].map (·,Mode.ordinary)) ++
  ([NT.Arguments,.TemplateLiteral,.SubstitutionTemplate].map (·,Mode.property))

def due (nt : NT) : Int := if nt = .ClassTail then 1 else 0
def ready (n : Int) : Cursor := ⟨0,.ordinary,n⟩
def beginAt (nt : NT) (m : Mode) : Cursor := ⟨0,m,due nt⟩

def accepts (s last : Cursor) : List Atom → Bool
  | [] => decide (s = last)
  | .word w :: more =>
    permits s (Operators.identify w) && accepts (move s (physical w).1 (Operators.identify w)) last more
  | .token nt _ :: more =>
    let next := move s (lexical nt).1 .ordinary
    (possibilities nt).all (fun k => permits s k && decide (move s (lexical nt).1 k = next)) &&
      accepts next last more
  | .call nt _ :: more =>
    if s.level = 0 then
      inputs.contains (nt,s.mode) && decide (due nt ≤ s.pending) &&
        accepts (ready (s.pending - due nt)) last more
    else decide (0 < s.level) && accepts (shift s (delta nt)) last more
  | _ => false

def verified (c : Config) (pair : NT × Mode) :=
  pair.1 == .Identifier || (rows c pair.1).all (accepts (beginAt pair.1 pair.2) (ready 0))

set_option smartUnfolding false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem certified (c : Config) : inputs.all (verified c) = true := by rfl

theorem child (p : Reads (beginAt nt s.mode) (ready 0) ts)
    (zero : s.level = 0) (enough : due nt ≤ s.pending) :
    Reads s (ready (s.pending - due nt)) ts := by
  intro n hn
  have h := p (s.pending - due nt + n) (by omega)
  have eq : raise (beginAt nt s.mode) (s.pending - due nt + n) = raise s n := by
    cases s
    simp [raise,beginAt] at *
    exact ⟨zero.symm,by omega⟩
  rw [eq] at h
  simpa [raise,ready] using h

private def Recurse (c : Config) (xs : List Node) :=
  ∀ {child env ts rest sub m}, Node.production child ts env sub ∈ xs →
    Licensed c child env ts rest sub → LexicalAudit.syntactic child →
    (child,m) ∈ inputs → Reads (beginAt child m) (ready 0) ts

private theorem Recurse.tail (p : Recurse c (x :: xs)) : Recurse c xs :=
  fun m => p (List.mem_cons_of_mem _ m)

private theorem project (h : Fits c env slots xs) (sup : Supplied c xs rest)
    (ok : accepts s last slots) (rec : Recurse c xs) :
    Reads s last (xs.flatMap Node.span) := by
  induction h generalizing s rest with
  | done =>
    cases of_decide_eq_true ok
    exact fun _ _ => rfl
  | word t _ ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    exact (Reads.word (t := t) (s := s) yes).trans (ih sup.tail more rec.tail)
  | @token _ _ child _ t _ _ ih =>
    cases sup.head with
    | token cat parsed =>
      obtain ⟨value,k⟩ := Operators.tokenInfo cat parsed
      obtain ⟨allowed,more⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨yes,plain⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allowed _ k)
      have start := Reads.word (t := t) (s := s) yes
      rw [value,of_decide_eq_true plain] at start
      exact start.trans (ih sup.tail more rec.tail)
  | @call nt _ ts _ _ _ _ syn lic _ ih =>
    rw [List.flatMap_cons,Node.span]
    rw [accepts] at ok
    split at ok
    · rename_i zero
      obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨mem,g⟩ := Bool.and_eq_true_iff.mp both
      have p := rec (.head _) lic syn (List.contains_iff_mem.mp mem)
      exact (child p zero (of_decide_eq_true g)).trans (ih sup.tail tail rec.tail)
    · obtain ⟨hi,tail⟩ := Bool.and_eq_true_iff.mp ok
      exact (Reads.hidden (of_decide_eq_true hi) syn lic).trans (ih sup.tail tail rec.tail)

theorem reads (p : Licensed c nt env ts rest xs) (syn : LexicalAudit.syntactic nt)
    (yes : (nt,m) ∈ inputs) : Reads (beginAt nt m) (ready 0) ts := by
  have test := List.all_eq_true.mp (certified c) _ yes
  rcases Bool.or_eq_true_iff.mp test with id|valid
  · change (nt == .Identifier) = true at id
    cases beq_iff_eq.mp id
    obtain ⟨t,rfl,e⟩ := Categories.identifier p
    have found : Operators.identify (spellingOf t) = .ordinary := by
      change kind (spellingOf t) = .ordinary at e
      unfold Operators.identify
      split
      · rename_i word
        rcases word with h|h|h <;> rw [h] at e <;> contradiction
      · exact e
    have dep : (stamp t).1 = 0 := by
      have eq := (summary p syn).balance
      rw [cons] at eq
      simpa [depth,delta] using eq
    have first := Reads.word (s := beginAt .Identifier m) (t := t)
      (by rw [found];cases m <;> rfl)
    rw [dep,found] at first
    cases m <;> exact first
  obtain ⟨_,mem,h⟩ := layout syn p
  rw [←p.span]
  apply project h (p.children syn) (List.all_eq_true.mp valid _ mem)
  intro child env part suffix sub m member lic inside pass
  exact reads lic inside pass
termination_by sizeOf xs
decreasing_by
  have smaller := List.sizeOf_lt_of_mem member
  simp only [Node.production.sizeOf_spec] at smaller
  omega

theorem row (h : Fits c env slots xs) (sup : Supplied c xs rest)
    (ok : accepts s last slots) : Reads s last (xs.flatMap Node.span) :=
  project h sup ok (fun _ lic syn yes => reads lic syn yes)

end Ecma262.Runtime.SourceAgreement.Localization.Statements.Sites.Headers
