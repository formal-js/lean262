module

public import Ecma262.Runtime.Script
public import Ecma262.Grammar.SupplementalFailure

@[expose] public section

namespace Ecma262.Runtime.SourceTranslation
open Grammar ScriptSyntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The path, grammar settings and tail-position flag are chosen by
the translation of the parent. These particular expressions have no
calls, references, or site allocations sensitive to those arguments. -/
def Gives (r : Realm) (opts : Options) (tree : Node) (value : Piece) : Prop :=
  tree.fold (compileNode r opts) = fun _ _ _ => .ok value

def layers : List NT :=
  [.Literal,.PrimaryExpression,.MemberExpression,.NewExpression,.LeftHandSideExpression,
   .UpdateExpression,.UnaryExpression,.ExponentiationExpression,.MultiplicativeExpression,
   .AdditiveExpression,.ShiftExpression,.RelationalExpression,.EqualityExpression,
   .BitwiseANDExpression,.BitwiseXORExpression,.BitwiseORExpression,.LogicalANDExpression,
   .LogicalORExpression,.CoalesceExpression,.CoalesceExpressionHead,.ShortCircuitExpression,
   .ConditionalExpression,.AssignmentExpression,.Expression]

def infixWords : List (NT × List Nat) :=
  [(.ExponentiationExpression,[42,42]),
   (.AdditiveExpression,[43]),(.AdditiveExpression,[45]),
   (.ShiftExpression,[60,60]),(.ShiftExpression,[62,62]),(.ShiftExpression,[62,62,62]),
   (.RelationalExpression,[60]),(.RelationalExpression,[62]),
   (.RelationalExpression,[60,61]),(.RelationalExpression,[62,61]),
   (.RelationalExpression,[105,110]),(.RelationalExpression,[105,110,115,116,97,110,99,101,111,102]),
   (.EqualityExpression,[61,61]),(.EqualityExpression,[33,61]),
   (.EqualityExpression,[61,61,61]),(.EqualityExpression,[33,61,61]),
   (.BitwiseANDExpression,[38]),(.BitwiseXORExpression,[94]),(.BitwiseORExpression,[124]),
   (.LogicalANDExpression,[38,38]),(.LogicalORExpression,[124,124]),
   (.CoalesceExpression,[63,63]),(.Expression,[44])]

def prefixWords : List (List Nat) :=
  [[118,111,105,100],[116,121,112,101,111,102],[43],[45],[126],[33]]

def factors : List (List Nat) := [[42],[47],[37]]

/-- A restriction of the tree language by syntactic alternatives only.
The full grammar supplies precedence, binding powers and lookahead.
Terminal spans, including virtual semicolons elsewhere, are unrestricted
except for the spelling needed to identify an operator. -/
inductive Expression : Node → Prop where
  | thisValue (spell : spelling w = [116,104,105,115]) :
      Expression (.production .PrimaryExpression ts ρ [.terminal w])
  | nullValue : Expression (.token .NullLiteral t [.production .NullLiteral ts ρ [.terminal w]])
  | boolean : Expression (.token .BooleanLiteral t [.production .BooleanLiteral ts ρ [.terminal w]])
  | chain (layer : nt ∈ layers) (inner : Expression x) :
      Expression (.production nt ts ρ [x])
  | group (left : spelling l = [40]) (inner : Expression x) (right : spelling u = [41]) :
      Expression (.production .ParenthesizedExpression ts ρ [.terminal l,x,.terminal u])
  | unary (word : spelling w ∈ prefixWords) (arg : Expression x) :
      Expression (.production .UnaryExpression ts ρ [.terminal w,x])
  | binary (op : (nt,spelling w) ∈ infixWords) (lhs : Expression x) (rhs : Expression y) :
      Expression (.production nt ts ρ [x,.terminal w,y])
  | factor (op : spelling w ∈ factors) (lhs : Expression x) (rhs : Expression y) :
      Expression (.production .MultiplicativeExpression ts ρ
        [x,.production .MultiplicativeOperator mid env [.terminal w],y])
  | conditional (q : spelling question = [63]) (c : spelling colon = [58])
      (test : Expression x) (yes : Expression y) (no : Expression z) :
      Expression (.production .ConditionalExpression ts ρ
        [x,.terminal question,y,.terminal colon,z])

variable {r : Realm} {opts : Options} {x y z : Node} {v u : Syntax.Expr}
  {ts w : Stream} {ρ : Env}

theorem terminal (w : Stream) : Gives r opts (.terminal w) (.word (spelling w)) := rfl

theorem layer (inside : Gives r opts x (.expr v)) :
    ∀ nt ∈ layers, Gives r opts (.production nt ts ρ [x]) (.expr v) := by
  unfold Gives at *
  simp only [layers,List.forall_mem_cons,List.not_mem_nil,
    Node.fold,Node.foldChildren,inside]
  repeat' first | exact rfl | constructor
  · cases x <;> rfl
  · exact fun _ h => h.elim

theorem infix_layer (lhs : Gives r opts x (.expr v)) (rhs : Gives r opts y (.expr u)) :
    ∀ op ∈ infixWords, spelling w = Prod.snd op →
    ∃ result, Gives r opts (.production op.1 ts ρ [x,.terminal w,y]) (.expr result) := by
  intro op mem spell
  have word := terminal (r := r) (opts := opts) w
  rw [spell] at word
  unfold Gives at *
  rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren,lhs,rhs,word]
  simp only [infixWords,List.mem_cons,List.not_mem_nil,or_false] at mem
  repeat' first | exact ⟨_,rfl⟩ | (rcases mem with rfl | mem) | subst op

theorem prefix_layer (inside : Gives r opts x (.expr v))
    (mem : spelling w ∈ prefixWords) :
    ∃ result, Gives r opts (.production .UnaryExpression ts ρ [.terminal w,x]) (.expr result) := by
  have word := terminal (r := r) (opts := opts) w
  unfold Gives at *
  rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,word,inside]
  have valid (strict moduleGoal web : Bool) :
      validExpressionNode strict moduleGoal web (.production .UnaryExpression ts ρ [.terminal w,x]) =
        true := by
    change (!(true && (spelling w == [100,101,108,101,116,101])) || _) = true
    simp only [prefixWords,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h | h | h | h | h | h <;> rw [h] <;> rfl
  simp only [prefixWords,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h
  all_goals
    rw [h]
    refine ⟨?_,?_⟩
    rotate_left
    funext path cfg tail
    unfold compileNode
    rw [valid]
    rfl

theorem factor_layer (lhs : Gives r opts x (.expr v)) (rhs : Gives r opts y (.expr u))
    (op : spelling w ∈ factors) (mid : Stream) (env : Env) :
    ∃ result, Gives r opts (.production .MultiplicativeExpression ts ρ
      [x,.production .MultiplicativeOperator mid env [.terminal w],y]) (.expr result) := by
  have word := terminal (r := r) (opts := opts) w
  unfold Gives at *
  rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren,
    lhs,rhs,Node.fold,Node.foldChildren,Node.foldChildren,word]
  simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at op
  rcases op with h | h | h <;> rw [h] <;> exact ⟨_,rfl⟩

theorem Expression.gives (r : Realm) (opts : Options) (expr : Expression x) :
    ∃ result, Gives r opts x (.expr result) := by
  induction expr with
  | @thisValue w ts ρ spell =>
    have word := terminal (r := r) (opts := opts) w
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,word,spell]
    exact ⟨_,rfl⟩
  | nullValue | boolean =>
    refine ⟨?_,?_⟩
    rotate_left
    funext path cfg tail
    cases cfg with
    | mk _ _ strict _ _ _ => cases strict <;> rfl
  | chain tag _ ih =>
    obtain ⟨v,inner⟩ := ih
    exact ⟨v,layer inner _ tag⟩
  | group left _ right ih =>
    obtain ⟨v,inner⟩ := ih
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren,
      inner,terminal (r := r) (opts := opts) _,terminal (r := r) (opts := opts) _,left,right]
    exact ⟨_,rfl⟩
  | unary op _ ih =>
    obtain ⟨_,inner⟩ := ih
    exact prefix_layer inner op
  | binary op _ _ lx ly =>
    obtain ⟨_,lhs⟩ := lx
    obtain ⟨_,rhs⟩ := ly
    exact infix_layer lhs rhs _ op rfl
  | factor op _ _ lx ly =>
    obtain ⟨_,lhs⟩ := lx
    obtain ⟨_,rhs⟩ := ly
    exact factor_layer lhs rhs op _ _
  | conditional q c _ _ _ ix iy iz =>
    obtain ⟨_,lhs⟩ := ix
    obtain ⟨_,yes⟩ := iy
    obtain ⟨_,no⟩ := iz
    unfold Gives at *
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Node.foldChildren,
      Node.foldChildren,Node.foldChildren,lhs,yes,no,terminal (r := r) (opts := opts) _,
      terminal (r := r) (opts := opts) _,q,c]
    exact ⟨_,rfl⟩

end Ecma262.Runtime.SourceTranslation
