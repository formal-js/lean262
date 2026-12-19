module

public import Ecma262.Runtime.SourceTranslation.Operators

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Nonterminals with no declarations, labels or private names in
the following closure. The permission to appear here is syntactic,
independent of the success of any translation or execution. -/
def tags : List NT :=
  layers ++ [.ParenthesizedExpression,.MultiplicativeOperator,.NullLiteral,.BooleanLiteral,
    .Statement,.StatementListItem,.StatementList,.ExpressionStatement,.EmptyStatement,
    .DebuggerStatement,.ThrowStatement,.ScriptBody,.Script,.Module,.ModuleBody,.ModuleItemList,
    .ModuleItem,.BlockStatement,.Block]

def questions : List NT := [.NewTarget,.SuperCall,.SuperProperty]

structure Neutral (n : Node) : Prop where
  functionFree : n.contains .FunctionDeclaration = false
  usingFree : StatementErrors.containsUsing n = false
  labels : ∀ mode ctx, Labels.inspect mode n ctx = false
  name : (n.symbol == some .IdentifierName) = false
  privateName : (n.symbol == some .PrivateIdentifier) = false
  privateValid : allPrivateIdentifiersValid n [] = true
  contains : ∀ q ∈ questions, (n.symbol == some q) = false ∧ containsNonterminal n q = false

variable {n : Node} {ts : Stream} {ρ : Env} {xs : List Node} {nt : NT}

theorem Neutral.terminal (w : Stream) : Neutral (.terminal w) :=
  ⟨rfl,rfl,fun _ _ => rfl,rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

private theorem except_tags (nt : NT) (tag : nt ∈ tags) :
    (nt == .FunctionDeclaration) = false ∧ (nt == .IdentifierName) = false ∧
    (nt == .PrivateIdentifier) = false ∧ ∀ q ∈ questions, (nt == q) = false := by
  revert nt
  simp only [tags,layers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
  intro nt tag
  repeat' first | exact ⟨rfl,rfl,rfl,by
                   intro q m
                   simp only [questions,List.mem_cons,List.not_mem_nil,or_false] at m
                   rcases m with rfl | rfl | rfl <;> rfl⟩
                | (rcases tag with rfl | tag) | subst nt

private theorem no_search (ok : ∀ x ∈ xs, Neutral x) (tag : nt ∈ tags)
    (q : NT) (goal : q ∈ questions) :
    containsNonterminal (.production nt ts ρ xs) q = false := by
  let children := xs.zip (xs.map (Node.fold (Contains.foldStep (.nt q))))
  have clear :
      Contains.has children .IdentifierName = false ∧
      (children.any fun (child,r) => Contains.instanceOf child (.nt q) || r.found) = false := by
    unfold children
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      have safe := ok x (.head _)
      obtain ⟨noId,none⟩ := ih (fun y m => ok y (.tail _ m))
      obtain ⟨name,absent⟩ := safe.contains q goal
      unfold containsNonterminal containsSymbol at absent
      unfold Contains.has at *
      simp only [List.map_cons,List.zip_cons_cons,List.any_cons,Contains.instanceOf,
        safe.name,name,absent,noId,Bool.false_or]
      exact ⟨trivial,none⟩
  have notAwait : (GrammarSymbol.nt q == .nt .AwaitExpression) = false := by
    simp only [questions,List.mem_cons,List.not_mem_nil,or_false] at goal
    rcases goal with rfl | rfl | rfl <;> rfl
  unfold containsNonterminal containsSymbol
  rw [Node.fold,Supplemental.fold_children]
  change Contains.search (.nt q) nt children = false
  simp only [tags,layers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  repeat' first | exact clear.2 | (rcases tag with rfl | tag) | subst nt
  all_goals simp [Contains.search,Contains.ordinaryOrGenerator,clear.1,clear.2,notAwait]

private theorem private_valid (ok : ∀ x ∈ xs, Neutral x) (tag : nt ∈ tags) :
    allPrivateIdentifiersValid (.production nt ts ρ xs) [] = true := by
  have plain : (xs.map allPrivateIdentifiersValid).all (· []) = true := by
    rw [List.all_eq_true]
    intro f mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (ok x m).privateValid
  have pair : (xs.zip (xs.map allPrivateIdentifiersValid)).all (fun (c,visit) =>
        if c.symbol == some .PrivateIdentifier then
          (identifierStringValue c).any ([] : List JSString).contains
        else visit []) = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at plain
      have tail := ih (fun y m => ok y (.tail _ m)) plain.2
      simp only [List.map_cons,List.zip_cons_cons,List.all_cons,(ok x (.head _)).privateName,
        Bool.false_eq_true,ite_false,(ok x (.head _)).privateValid,tail,Bool.true_and]
  unfold allPrivateIdentifiersValid
  rw [Node.fold,Supplemental.fold_children]
  simp only [tags,layers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  repeat' first | exact plain | exact pair | (rcases tag with rfl | tag) | subst nt

private theorem no_labels (ok : ∀ x ∈ xs, Neutral x) (tag : nt ∈ tags)
    (mode : Labels.Check) (ctx : Labels.Context) :
    Labels.inspect mode (.production nt ts ρ xs) ctx = false := by
  have clear (s : Labels.Context) : (xs.map (Labels.inspect mode)).any (· s) = false := by
    simp only [List.any_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.any_cons,Function.comp_apply,(ok x (.head _)).labels, Bool.false_or]
      exact ih (fun y m => ok y (.tail _ m))
  unfold Labels.inspect
  rw [Node.fold,Supplemental.fold_children]
  simp only [tags,layers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
  repeat' first | exact rfl | exact clear _ | (rcases tag with rfl | tag) | subst nt

theorem Neutral.parent (tag : nt ∈ tags) (ok : ∀ x ∈ xs, Neutral x) :
    Neutral (.production nt ts ρ xs) := by
  obtain ⟨func,name,priv,other⟩ := except_tags nt tag
  refine ⟨?_,?_,no_labels ok tag,name,priv,private_valid ok tag,
    fun q mem => ⟨other q mem,no_search ok tag q mem⟩⟩
  · unfold Node.contains
    rw [Node.fold,Supplemental.fold_children]
    change ((nt == .FunctionDeclaration) || (xs.map (Node.contains .FunctionDeclaration)).any id) = false
    rw [func,Bool.false_or]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.any_cons,id_eq,(ok x (.head _)).functionFree,Bool.false_or]
      exact ih (fun y m => ok y (.tail _ m))
  · have clear : (xs.map StatementErrors.containsUsing).any id = false := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons,List.any_cons,id_eq,(ok x (.head _)).usingFree,Bool.false_or]
        exact ih (fun y m => ok y (.tail _ m))
    unfold StatementErrors.containsUsing
    rw [Node.fold,Supplemental.fold_children]
    simp only [tags,layers,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at tag
    repeat' first | exact rfl | exact clear | (rcases tag with rfl | tag) | subst nt

theorem infix_tag {op : List Nat} (mem : (nt,op) ∈ infixWords) : nt ∈ tags := by
  have all : ∀ pair ∈ infixWords, pair.1 ∈ tags := by
    simp only [infixWords,List.forall_mem_cons,List.not_mem_nil]
    repeat' first | exact fun _ h => h.elim | apply And.intro | decide
  exact all _ mem

theorem Expression.neutral (expr : Expression n) : Neutral n := by
  induction expr with
  | nullValue | boolean =>
    refine ⟨rfl,rfl,fun _ _ => rfl,rfl,rfl,rfl,?_⟩
    intro q mem
    simp only [questions,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  | chain tag _ ih =>
    exact Neutral.parent (List.mem_append_left _ tag) (by simpa using ih)
  | binary op _ _ lhs rhs =>
    apply Neutral.parent (infix_tag op)
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨lhs,.terminal _,rhs,fun _ h => h.elim⟩
  | factor _ _ _ lhs rhs =>
    apply Neutral.parent (by decide)
    simp only [List.forall_mem_cons,List.not_mem_nil]
    exact ⟨lhs,.parent (by decide) (by simp [Neutral.terminal]),rhs,fun _ h => h.elim⟩
  | _ =>
    apply Neutral.parent (by decide)
    simp_all [Neutral.terminal]

theorem Neutral.validLabels (safe : Neutral n) (cfg : Config) : validLabelsFor cfg n = true := by
  simp [validLabelsFor,Grammar.validLabels,containsDuplicateLabels,containsUndefinedBreakTarget,
    containsUndefinedContinueTarget,safe.labels]

end Ecma262.Runtime.SourceTranslation
