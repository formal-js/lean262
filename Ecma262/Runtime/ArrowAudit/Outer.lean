module

public import Ecma262.Runtime.ArrowAudit.Call
public import Ecma262.Runtime.ExpressionSource

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrowAudit
open Grammar ASI ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Identify the arrow alternatives without relying on the compiler's
success or the value it returned. -/
def arrowChoice (n : Node) : Bool :=
  n.children.head?.any fun child =>
    child.symbol == some .ArrowFunction || child.symbol == some .AsyncArrowFunction

def selectsArrow (n : Node) : Bool := match n.children with | [a] => arrowChoice a | _ => false

variable {c : Config} {ρ σ : Env} {ts rest span es : Grammar.Stream}
  {a b tree term : Node} {r : Rule} {nt : NT}

private theorem singleton (goal : nt = .Expression ∨ nt = .AssignmentExpression)
    (step : Refines c (.production nt span ρ [a]) tree) :
    ∃ x, tree = .production nt span ρ [x] ∧ Refines c a x := by
  generalize eq : [a] = ns at step
  rcases goal with rfl|rfl
  all_goals
    cases step with
    | unchanged => cases eq; exact ⟨_,rfl,.unchanged⟩
    | production kids =>
      cases eq
      cases kids with
      | cons first endp => cases endp; exact ⟨_,rfl,first⟩
    | @assignment _ before after _ _ _ _ _ _ use _ _ _ =>
      have lengths := congrArg List.length eq
      simp at lengths
      have empty : after = [] := List.length_eq_zero_iff.mp (by omega)
      subst after
      cases before <;> simp [Supplemental.assignmentContext] at use

inductive Assignment : Node → Prop where
  | arrow {nt : NT} {tree : Node} {span : Grammar.Stream} {ρ : Env} (shape : Shape nt tree head params body)
      (exactSpan : tree.span = span) :
      Assignment (.production .AssignmentExpression span ρ [tree])

private theorem sameSpan (step : Refines c (.production nt ts ρ xs) tree) (mask : List Bool) :
    (restoreSpans mask tree).span = written mask ts := by
  cases step <;> rfl

private theorem assignment (rule : r ∈ productions c .AssignmentExpression)
    (p : Derivation c (productions c) ρ r.rhs ts rest)
    (matchSpan : ts = span ++ rest)
    (chosen : arrowChoice (.production .AssignmentExpression span ρ p.forest))
    (step : Refines c (.production .AssignmentExpression span ρ p.forest) tree)
    (complete : fullyRefined tree) (mask : List Bool) :
    Assignment (restoreSpans mask tree) := by
  change _ ∈ rulesAssignmentExpression at rule
  simp only [rulesAssignmentExpression,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases p with
    | call member _ inner _ z =>
      first
      | contradiction
      | cases z
        simp only [Derivation.forest] at step
        obtain ⟨x,rfl,change⟩ := singleton (.inr rfl) step
        have done := ((Supplemental.complete_iff _).mp complete).2 _ (List.mem_cons_self ..)
        have eq := List.append_cancel_right matchSpan
        subst span
        first
        | obtain ⟨_,_,_,shape⟩ := generated_ordinary member inner change done mask
          exact .arrow shape (sameSpan change mask)
        | obtain ⟨_,_,_,shape⟩ := generated_async member inner change done mask
          exact .arrow shape (sameSpan change mask)

inductive Expression : Node → Prop where
  | arrow {nt : NT} {tree : Node} {ts : Grammar.Stream} {ρ σ : Env} (shape : Shape nt tree head params body)
      (exactSpan : tree.span = ts) :
      Expression (.production .Expression ts ρ [.production .AssignmentExpression ts σ [tree]])

private theorem expression_rule (rule : r ∈ productions c .Expression)
    (sub : Derivation c (productions c) ρ r.rhs ts rest)
    (matchSpan : ts = span ++ rest)
    (chosen : selectsArrow (.production .Expression span ρ sub.forest))
    (step : Refines c (.production .Expression span ρ sub.forest) tree)
    (complete : fullyRefined tree) (mask : List Bool) :
    Expression (restoreSpans mask tree) := by
  change _ ∈ rulesExpression at rule
  simp only [rulesExpression,List.mem_cons,List.not_mem_nil,or_false] at rule
  rcases rule with rfl|rfl
  · cases sub with
    | call member _ inner _ endp =>
      cases endp
      simp only [Derivation.forest] at step
      obtain ⟨x,rfl,change⟩ := singleton (.inl rfl) step
      have done := ((Supplemental.complete_iff _).mp complete).2 _ (List.mem_cons_self ..)
      have eq := List.append_cancel_right matchSpan
      subst span
      have result := assignment member inner rfl chosen change done mask
      change Expression (.production _ _ _ [restoreSpans mask x])
      have eq := sameSpan change mask
      generalize restoreSpans mask x = y at result eq ⊢
      cases result with
      | arrow shape exactSpan =>
        rw [←eq]
        exact .arrow shape exactSpan
  · cases sub with
    | call _ _ inner _ tail =>
      cases tail <;> contradiction

theorem outer (parse : Parse c .Expression args ts)
    (chosen : selectsArrow (root parse))
    (refined : FullyRefines c (root parse) tree) (mask : List Bool) :
    Expression (restoreSpans mask tree) := by
  cases parse with
  | call rule _ sub _ z =>
    cases z
    exact expression_rule rule sub (List.append_nil _).symm chosen refined.refines refined.complete mask

def wrapper (ts : Grammar.Stream) (ρ : Env) (span : Grammar.Stream) (σ : Env) (tree : Node) :=
  Node.production .Expression ts ρ [.production .AssignmentExpression span σ [tree]]

def Setup (cfg : Config) (nt : NT) (head body : Node)
    (first second : Syntax.Translation Piece) : Prop :=
  validLabelsFor (inner cfg body) body ∧
  (nt == .ArrowFunction && (containsNonterminal head .YieldExpression ||
    containsNonterminal head .AwaitExpression)) = false ∧
  ∃ ps code, first = .ok (.params ps) ∧ second = .ok (.body code) ∧
    (hasUseStrictDirective body → simpleParameters ps) ∧
    code.freeBreak = false ∧ code.freeContinue = false ∧ code.namesValid ∧
    ¬ ∃ s, s ∈ parameterNames ps ∧ s ∈ code.lexical.map LexicalName.name

theorem steps_success {cfg : Config} {path : List Nat} {head params body : Node}
    {first second : Syntax.Translation Piece} :
    steps cfg path nt tree head params body first second = .ok answer ↔
      Setup cfg nt head body first second ∧
        answer = .expr (arrowExpression (syntaxOf cfg path nt tree params body)) := by
  unfold steps Setup
  cases labels : validLabelsFor (inner cfg body) body
  · simp only [Bool.false_eq_true,false_and]
    exact iff_of_false (by intro h; cases h) id
  cases first with
  | error => simp only [reduceCtorEq,false_and,exists_false,and_false]; exact iff_of_false (by intro h; cases h) id
  | ok x =>
    cases x <;> try (simp only [Except.ok.injEq,reduceCtorEq,false_and,exists_false,and_false]; exact iff_of_false (by intro h; cases h) id)
    cases second with
    | error => simp only [reduceCtorEq,false_and,and_false,exists_false]; exact iff_of_false (by intro h; cases h) id
    | ok y =>
      cases y <;> try (simp only [Except.ok.injEq,reduceCtorEq,false_and,exists_false,and_false]; exact iff_of_false (by intro h; cases h) id)
      simp only [Bind.bind,Except.bind,ite_true,Except.ok.injEq,Piece.params.injEq,Piece.body.injEq,
        true_and]
      split
      · rename_i no
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at no
        simp [no.1,no.2]
      split
      · rename_i bad
        simp at bad
        constructor
        · intro eq; cases eq
        · intro h; grind
      split
      · rename_i bad
        simp at bad
        constructor
        · intro eq; cases eq
        · intro h; grind
      simp [pure,Except.pure] at *
      grind

private def childSteps (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (nt : NT) (x : Node) (tail : Bool) : Syntax.Translation (List Piece) :=
  (Node.foldChildren (compileNode r opts) [x]).zipIdx.mapM fun (g,i) => do
    let part ← g (i::path) cfg (Tail.child nt [x] i && tail)
    if nt == .IfStatement then ifArm cfg [x][i]? part else pure part

private theorem passthrough {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
    {x : Node} {tail : Bool} (goal : nt = .Expression ∨ nt = .AssignmentExpression)
    (first : x.fold (compileNode r opts) (0::path) cfg tail = answer)
    (ordinary : ∀ p, answer = .ok p → ∃ e, p = .expr e) :
    (Node.production nt ts ρ [x]).fold (compileNode r opts) path cfg tail = answer := by
  have noIf : (nt == .IfStatement) = false := by rcases goal with rfl|rfl <;> rfl
  have same : Tail.child nt [x] 0 = true := by rcases goal with rfl|rfl <;> rfl
  have sub : childSteps r opts cfg path nt x tail = (do return [← answer]) := by
    unfold childSteps
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [same,noIf,Bool.and_true,Bool.true_and,first]
    cases answer <;> rfl
  rcases goal with rfl|rfl
  all_goals
    conv =>
      lhs; rw [Node.fold]; delta compileNode; whnf; arg 2
      change childSteps r opts cfg path _ x tail
      rw [sub]
    cases answer with
    | ok p => obtain ⟨_,rfl⟩ := ordinary p rfl; rfl
    | error => rfl

theorem Shape.wrapped (shape : Shape nt tree head params body) (done : fullyRefined tree)
    (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool) :
    (wrapper ts ρ span σ tree).fold (compileNode r opts) path cfg tail =
      translateBody r cfg opts tree (0::0::path) := by
  have ordinary : ∀ p, translateBody r cfg opts tree (0::0::path) = .ok p → ∃ e, p = .expr e := by
    intro p ok
    rw [shape.translate done,steps_success] at ok
    exact ⟨_,ok.2⟩
  apply passthrough (.inl rfl) _ ordinary
  apply passthrough (.inr rfl) _ ordinary
  rw [shape.fold,translateBody,ready done]
  exact (shape.fold r opts cfg _ _).symm

end Ecma262.Runtime.ArrowAudit
