module

public import Ecma262.Grammar.FunctionEarlyAuditParameters
public import Ecma262.Grammar.FunctionEarlyAuditScanner
public import Ecma262.Grammar.SourceCode
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.FunctionEarlyAudit
open SourceCode Supplemental
set_option maxRecDepth 16384
set_option maxHeartbeats 2300000

variable {c : Config} {x y : Node} {xs ys : List Node} {ts : Stream} {ρ : Env}
    {cover arrow body : Node}

/-- The raw call cover supplies Contains, whereas the supplemental head
and its descendants supply parameter names, simplicity and binding checks.
No suspension in a discarded cover can be hidden by re-parsing the head. -/
theorem async_head (tag : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (complete : FullyRefines c (.production .AsyncArrowFunction ts ρ [cover,arrow,body]) y) :
    containsNonterminal cover .YieldExpression = false ∧
    containsNonterminal cover .AwaitExpression = false ∧
    ∃ (parse : Parse c .AsyncArrowHead [] cover.span) (head result : Node),
      y = .production .AsyncArrowFunction ts ρ [head,arrow,result] ∧
      FullyRefines c (root parse) head ∧ FullyRefines c body result := by
  obtain ⟨step,done⟩ := complete
  generalize equation : [cover,arrow,body] = children at step
  cases step with
  | unchanged =>
    subst children
    have no := ((complete_iff _).mp done).1
    simp [request,tag] at no
  | production below =>
    subst children
    cases below with
    | cons h t =>
      cases t with
      | cons _ t =>
        cases t with
        | cons _ t =>
          cases t
          have no := ((complete_iff _).mp done).1
          simp [request,←h.symbol,tag] at no
  | asyncArrow _ _ valid parse sub rest =>
    cases equation
    simp only [validAsyncCover,Bool.not_eq_true',Bool.or_eq_false_iff] at valid
    have kids := ((complete_iff _).mp done).2
    exact ⟨valid.1,valid.2,parse,_,_,rfl,⟨sub,kids _ (.head _)⟩,
      ⟨rest,kids _ (.tail _ (.tail _ (.head _)))⟩⟩
  | assignment _ _ used _ _ _ =>
    simp [assignmentContext] at used

private theorem related (steps : RefinesChildren c xs ys) (mem : x ∈ xs) :
    ∃ y ∈ ys, Refines c x y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a as ih =>
    cases steps with | cons h t =>
      rcases List.mem_cons.mp mem with rfl|there
      · exact ⟨_,.head _,h⟩
      · obtain ⟨_,inTail,p⟩ := ih t there
        exact ⟨_,.tail _ inTail,p⟩

/-- A path through productions which do not replace a child. In
particular it may traverse arbitrarily many enclosing functions. -/
def stable (nt : NT) (xs : List Node) : Bool :=
  ![NT.PrimaryExpression,.CallExpression,.UnaryExpression,.ArrowParameters,
    .AsyncArrowFunction,.AwaitUsingDeclaration].contains nt &&
    !xs.any (fun n => n.symbol == some .LeftHandSideExpression)

/-- Rejection by an original async-arrow cover can be established even
when its exact same source span admits a well-formed AsyncArrowHead. -/
inductive Blocked : Node → Prop where
  | here {t : Stream} {env : Env} {a tok b : Node}
      (tag : a.symbol = some .CoverCallExpressionAndAsyncArrowHead)
      (bad : validAsyncCover a = false) :
      Blocked (.production .AsyncArrowFunction t env [a,tok,b])
  | via {nt : NT} {t : Stream} {env : Env} {cs : List Node} {i : Nat} {child : Node}
      (fixed : stable nt cs = true) (found : cs[i]? = some child)
      (bad : Blocked child) : Blocked (.production nt t env cs)

theorem Blocked.exhausted (bad : Blocked x) : Exhausted c x := by
  rw [exhausted_iff]
  induction bad with
  | here tag invalid =>
    rintro ⟨_,ready⟩
    obtain ⟨noY,noA,_⟩ := async_head tag ready
    simp [validAsyncCover,noY,noA] at invalid
  | via fixed found _ ih =>
    have mem := List.mem_of_getElem? found
    rintro ⟨_,p,done⟩
    have complete := ((complete_iff _).mp done).2
    cases p with
    | unchanged => exact ih ⟨_,.unchanged,complete _ mem⟩
    | production below =>
      obtain ⟨_,seen,step⟩ := related below mem
      exact ih ⟨_,step,complete _ seen⟩
    | assignment cover tag _ _ _ _ =>
      have skip := (Bool.and_eq_true_iff.mp fixed).2
      simp [tag] at skip
    | _ => contradiction

/-- No regular-expression premise is being dropped. A complete
syntactic proof suffices exactly when no lexical subtree in this
particular derivation can issue a RegExp validation obligation. -/
theorem expressions {web json : Bool}
    (checked : ExpressionErrors.check c web json x = .ok ())
    (absent : x.contains .RegularExpressionLiteral = false) :
    ValidExpressions c web json x := by
  refine ⟨checked,?_⟩
  clear checked
  induction x using childrenInduction with
  | step node ih =>
    have children : ∀ y ∈ node.children, y.contains .RegularExpressionLiteral = false := by
      cases node <;> simp only [Node.contains,Node.fold,fold_children,Bool.or_eq_false_iff,
        List.any_eq_false,List.mem_map,Node.children] at absent ⊢
      all_goals first | simp | skip
      all_goals intro y mem; exact Bool.eq_false_iff.mpr (absent.2 _ ⟨_,mem,rfl⟩)
    have sub := fun y mem => ih y mem (children y mem)
    cases node with
    | terminal => simp [Node.fold]
    | production =>
      rw [Node.fold,fold_children]
      intro p m
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
      exact sub _ mem
    | token nt t cs =>
      by_cases eq : nt = .RegularExpressionLiteral
      · subst nt; contradiction
      rw [Node.fold,fold_children]
      split
      · rename_i equal; cases equal; contradiction
      intro p m
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp m
      exact sub _ mem

private theorem parsed (nt : NT) {span : Stream} (p : Parse c nt [] span) :
    (root p).symbol = some nt := by
  cases p with | call _ _ _ _ rest => cases rest; rfl

/-- Exact supplemental criterion, including sufficiency without any
negative Contains condition on the replacement head. The arrow token
itself has no supplemental obligations. -/
theorem async_head_iff (tok : Stream)
    (tag : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead) :
    FullyRefines c (.production .AsyncArrowFunction ts ρ [cover,.terminal tok,body]) y ↔
    containsNonterminal cover .YieldExpression = false ∧
    containsNonterminal cover .AwaitExpression = false ∧
    ∃ (parse : Parse c .AsyncArrowHead [] cover.span) (head result : Node),
      y = .production .AsyncArrowFunction ts ρ [head,.terminal tok,result] ∧
      FullyRefines c (root parse) head ∧ FullyRefines c body result := by
  refine ⟨async_head tag,?_⟩
  rintro ⟨noY,noA,parse,head,result,rfl,⟨step,sub⟩,⟨b,done⟩⟩
  have kind := parsed _ parse
  refine ⟨.asyncArrow _ tag (by simp [validAsyncCover,noY,noA]) parse step b, ?_⟩
  rw [complete_iff]
  constructor
  · simp only [request,← step.symbol,kind]; rfl
  · simp only [Node.children,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl)
    · exact sub
    · rfl
    · exact done

private theorem check_head (tok : Stream) (cfg : Config)
    (tag : x.symbol = some .AsyncArrowHead) (kind : body.symbol = some .AsyncConciseBody) :
    checkFunction cfg (.production .AsyncArrowFunction ts ρ [x,.terminal tok,body]) = .ok () ↔
    Parameters cfg.strict true x body := by
  rw [← parameters_iff]
  cases x <;> cases body <;> simp only [Node.symbol,Option.some.injEq] at tag kind <;>
    first | contradiction | cases tag; cases kind; exact (show
      (do checkParameters cfg.strict true _ _; pure () : ModuleResult Unit) = .ok () ↔ _
      from by cases checkParameters cfg.strict true _ _ <;> simp [Bind.bind,Except.bind,pure,Except.pure])

/-- For the call-cover alternative this combines the original Contains
tests, the existence of the required reparse, both final refinements,
and the complete local early-error test on the resulting function.
The checks at descendants remain separate, as in checkTreeMode. -/
theorem checked_head_iff (tok : Stream) (cfg : Config)
    (tag : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
    (kind : body.symbol = some .AsyncConciseBody) :
    (FullyRefines c (.production .AsyncArrowFunction ts ρ [cover,.terminal tok,body]) y ∧
      checkFunction cfg y = .ok ()) ↔
    containsNonterminal cover .YieldExpression = false ∧
    containsNonterminal cover .AwaitExpression = false ∧
    ∃ (parse : Parse c .AsyncArrowHead [] cover.span) (head result : Node),
      y = .production .AsyncArrowFunction ts ρ [head,.terminal tok,result] ∧
      FullyRefines c (root parse) head ∧ FullyRefines c body result ∧
      Parameters cfg.strict true head result := by
  rw [async_head_iff _ tag]
  constructor
  · rintro ⟨⟨ny,na,parse,head,result,rfl,h,b⟩,ok⟩
    exact ⟨ny,na,parse,_,_,rfl,h,b,(check_head tok cfg
      (h.refines.symbol.symm.trans (parsed _ parse)) (b.refines.symbol.symm.trans kind)).mp ok⟩
  · rintro ⟨ny,na,parse,head,result,rfl,h,b,ok⟩
    exact ⟨⟨ny,na,parse,_,_,rfl,h,b⟩,(check_head tok cfg
      (h.refines.symbol.symm.trans (parsed _ parse)) (b.refines.symbol.symm.trans kind)).mpr ok⟩

end Ecma262.Grammar.FunctionEarlyAudit
