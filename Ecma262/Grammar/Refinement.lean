module

public import Ecma262.Grammar.Contains.Core

@[expose] public section

namespace Ecma262.Grammar

def arrowArgs (env : Env) : List Argument :=
  [if env .Yield then .on .Yield else .off .Yield,
   if env .Await then .on .Await else .off .Await]

/-- Static Semantics: IsDestructuring. Chain productions pass the
question down only through the bare primary-expression path. In particular,
`({})`, `{}.x`, and a call on a literal do not select an assignment pattern. -/
def isDestructuring (tree : Node) : Bool :=
  tree.fold fun node below =>
    match node, below with
    | .production .MemberExpression _ _
        [.production .PrimaryExpression _ _ [literal]], _ =>
      literal.symbol == some .ObjectLiteral || literal.symbol == some .ArrayLiteral
    | .production .NewExpression _ _ [.production .MemberExpression ..], [result]
    | .production .LeftHandSideExpression _ _ [.production .NewExpression ..], [result] =>
      result
    | .production .ForDeclaration _ _ children, _ =>
      (children.zip below).any fun (child,result) => child.symbol == some .ForBinding && result
    | .production .ForBinding _ _ [binding], _ => binding.symbol == some .BindingPattern
    | _, _ => false

namespace Supplemental

def terminal (node : Node) (text : List Nat) : Bool :=
  node.symbol.isNone && node.text == text

/-- Only the three left-hand-side alternatives of ForInOfStatement can
require AssignmentPattern. Annex B's var-initializer alternative cannot. -/
def forTarget (before after : List Node) : Bool :=
  match before, after with
  | [f,lp], [op,rhs,rp,stmt] =>
    terminal f [102,111,114] && terminal lp [40] && terminal rp [41] &&
    stmt.symbol == some .Statement &&
      ((terminal op [105,110] && rhs.symbol == some .Expression) ||
       (terminal op [111,102] && rhs.symbol == some .AssignmentExpression))
  | [f,aw,lp], [op,rhs,rp,stmt] =>
    terminal f [102,111,114] && terminal aw [97,119,97,105,116] &&
    terminal lp [40] && terminal op [111,102] && rhs.symbol == some .AssignmentExpression &&
    terminal rp [41] && stmt.symbol == some .Statement
  | _, _ => false

def assignmentContext (nt : NT) (before : List Node) (lhs : Node) (after : List Node) : Bool :=
  lhs.symbol == some .LeftHandSideExpression && isDestructuring lhs &&
    match nt, before, after with
    | .AssignmentExpression, [], [op,rhs] =>
      terminal op [61] && rhs.symbol == some .AssignmentExpression
    | .ForInOfStatement, _, _ => forTarget before after
    | .DestructuringAssignmentTarget, [], [] => true
    | _, _, _ => false

/-- A single local obligation. Each relevant alternative has at most one
covered child. Its siblings keep their own independent early errors. -/
structure Request where
  index : Nat
  cover : Node
  goal : NT
  args : List Argument

def assignmentRequest (nt : NT) (env : Env) (before : List Node) (lhs : Node)
    (after : List Node) : Option Request :=
  if assignmentContext nt before lhs after then
    some ⟨before.length,lhs,.AssignmentPattern,arrowArgs env⟩
  else none

def request : Node → Option Request
  | .production .PrimaryExpression _ env [c] =>
    if c.symbol == some .CoverParenthesizedExpressionAndArrowParameterList then
      some ⟨0,c,.ParenthesizedExpression,arrowArgs env⟩ else none
  | .production .ArrowParameters _ env [c] =>
    if c.symbol == some .CoverParenthesizedExpressionAndArrowParameterList then
      some ⟨0,c,.ArrowFormalParameters,arrowArgs env⟩ else none
  | .production .CallExpression _ env [c] =>
    if c.symbol == some .CoverCallExpressionAndAsyncArrowHead then
      some ⟨0,c,.CallMemberExpression,arrowArgs env⟩ else none
  | .production .AsyncArrowFunction _ _ [c,_,_] =>
    if c.symbol == some .CoverCallExpressionAndAsyncArrowHead then
      some ⟨0,c,.AsyncArrowHead,[]⟩ else none
  | .production .UnaryExpression _ env [c] =>
    if c.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      some ⟨0,c,.AwaitExpression,[if env .Yield then .on .Yield else .off .Yield]⟩ else none
  | .production .AwaitUsingDeclaration _ _ [c,_,_] =>
    if c.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      some ⟨0,c,.AwaitUsingDeclarationHead,[]⟩ else none
  | .production .AssignmentExpression _ env (lhs :: rest) =>
    assignmentRequest .AssignmentExpression env [] lhs rest
  | .production .DestructuringAssignmentTarget _ env [lhs] =>
    assignmentRequest .DestructuringAssignmentTarget env [] lhs []
  | .production .ForInOfStatement _ env [f,lp,lhs,op,rhs,rp,stmt] =>
    assignmentRequest .ForInOfStatement env [f,lp] lhs [op,rhs,rp,stmt]
  | .production .ForInOfStatement _ env [f,aw,lp,lhs,op,rhs,rp,stmt] =>
    assignmentRequest .ForInOfStatement env [f,aw,lp] lhs [op,rhs,rp,stmt]
  | _ => none

abbrev Request.Parse (r : Request) (c : Config) :=
  Grammar.Parse c r.goal r.args r.cover.span

/-- A negative witness must refute every parse of the complete matched
span. Absence of a supplied derivation alone is not an early error. -/
inductive Failure (c : Config) : Node → Prop where
  | impossible (required : request node = some r) (noParse : ¬ Nonempty (r.Parse c)) :
      Failure c node
  | replacement (required : request node = some r) (parse : r.Parse c)
      (inner : Failure c (root parse)) : Failure c node
  | child (atIndex : node.children[i]? = some sub)
      (active : ∀ r, request node = some r → r.index ≠ i)
      (inner : Failure c sub) : Failure c node

end Supplemental

/- A cover is replaced only under the corresponding goal and only with a
derivation consuming precisely the matched tokens, including intervening trivia.
The replacement can itself contain covers. -/
mutual
inductive Refines (c : Config) : Node → Node → Prop where
  | unchanged : Refines c tree tree
  | production (below : RefinesChildren c xs ys) :
      Refines c (.production nt ts env xs) (.production nt ts env ys)
  | grouping (cover : Node) (kind : cover.symbol = some .CoverParenthesizedExpressionAndArrowParameterList)
      (parse : Parse c .ParenthesizedExpression (arrowArgs env) cover.span)
      (sub : Refines c (root parse) replacement) :
      Refines c (.production .PrimaryExpression ts env [cover])
        (.production .PrimaryExpression ts env [replacement])
  | callMember (cover : Node) (kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
      (parse : Parse c .CallMemberExpression (arrowArgs env) cover.span)
      (sub : Refines c (root parse) replacement) :
      Refines c (.production .CallExpression ts env [cover])
        (.production .CallExpression ts env [replacement])
  | awaitExpression (cover : Node) (kind : cover.symbol = some .CoverAwaitExpressionAndAwaitUsingDeclarationHead)
      (parse : Parse c .AwaitExpression [if env .Yield then .on .Yield else .off .Yield] cover.span)
      (sub : Refines c (root parse) replacement) :
      Refines c (.production .UnaryExpression ts env [cover])
        (.production .UnaryExpression ts env [replacement])
  | arrow (cover : Node) (kind : cover.symbol = some .CoverParenthesizedExpressionAndArrowParameterList)
      (parse : Parse c .ArrowFormalParameters (arrowArgs env) cover.span)
      (sub : Refines c (root parse) replacement) :
      Refines c (.production .ArrowParameters ts env [cover])
        (.production .ArrowParameters ts env [replacement])
  | asyncArrow (cover : Node) (kind : cover.symbol = some .CoverCallExpressionAndAsyncArrowHead)
      (valid : validAsyncCover cover = true)
      (parse : Parse c .AsyncArrowHead [] cover.span)
      (sub : Refines c (root parse) replacement) (bodySub : Refines c body result) :
      Refines c (.production .AsyncArrowFunction ts env [cover,arrowToken,body])
        (.production .AsyncArrowFunction ts env [replacement,arrowToken,result])
  | awaitUsing (cover : Node) (kind : cover.symbol = some .CoverAwaitExpressionAndAwaitUsingDeclarationHead)
      (parse : Parse c .AwaitUsingDeclarationHead [] cover.span) (rest : Refines c bindings bindingsOut) :
      Refines c (.production .AwaitUsingDeclaration ts env [cover,bindings,semi])
        (.production .AwaitUsingDeclaration ts env [root parse,bindingsOut,semi])
  | assignment (cover : Node) (kind : cover.symbol = some .LeftHandSideExpression)
      (whereUsed : Supplemental.assignmentContext nt before cover after = true)
      (parse : Parse c .AssignmentPattern (arrowArgs env) cover.span)
      (sub : Refines c (root parse) replacement) (rest : RefinesChildren c after out) :
      Refines c (.production nt ts env (before ++ cover :: after))
        (.production nt ts env (before ++ replacement :: out))
inductive RefinesChildren (c : Config) : List Node → List Node → Prop where
  | nil : RefinesChildren c [] []
  | cons (head : Refines c x y) (tail : RefinesChildren c xs ys) :
      RefinesChildren c (x :: xs) (y :: ys)
end

theorem Refines.span (h : Refines c x y) : x.span = y.span := by
  cases h <;> rfl

theorem Refines.symbol (h : Refines c x y) : x.symbol = y.symbol := by
  cases h <;> rfl

theorem root_span (parse : Parse c goal args ts) : (root parse).span = ts := by
  cases parse with
  | call _ _ _ _ next => cases next; rfl

theorem RefinesChildren.spans (h : RefinesChildren c xs ys) :
    xs.map Node.span = ys.map Node.span := by
  cases h with
  | nil => rfl
  | cons head tail => simp only [List.map_cons, head.span, tail.spans]

/-- Every sibling after a replacement starts at the same position in
the augmented token stream. This also preserves the offset into ASI's
mask of virtual semicolons. -/
theorem Refines.childSpans (h : Refines c x y) :
    x.children.map Node.span = y.children.map Node.span := by
  cases h with
  | unchanged => rfl
  | production below => exact below.spans
  | grouping _ _ _ sub | callMember _ _ _ sub | awaitExpression _ _ _ sub
  | arrow _ _ _ sub =>
    simp only [Node.children, List.map_cons, ← sub.span, root_span]
  | asyncArrow _ _ _ _ sub bodySub =>
    simp only [Node.children, List.map_cons, ← sub.span, root_span, bodySub.span]
  | awaitUsing _ _ _ rest =>
    simp only [Node.children, List.map_cons, root_span, rest.span]
  | assignment _ _ _ _ sub rest =>
    simp only [Node.children, List.map_append, List.map_cons, ← sub.span, root_span, rest.spans]

/-- This condition checks the resulting tree, never a discarded
generalized subtree. Its use with `Refines` ensures every replacement is
witnessed by a derivation of the required goal on precisely that span. -/
def fullyRefined (tree : Node) : Bool :=
  tree.fold fun node below => (Supplemental.request node).isNone && below.all id

structure FullyRefines (c : Config) (raw tree : Node) : Prop where
  refines : Refines c raw tree
  complete : fullyRefined tree = true

namespace Supplemental

/-- The call and unary covers have exactly the same right-hand sides as
their supplemental productions. No token parsing decision changes. -/
def callMemberParse (cover : Parse c .CoverCallExpressionAndAsyncArrowHead args ts) :
    Parse c .CallMemberExpression args ts :=
  match cover with
  | .call rule enabled sub check next => .call rule enabled sub check next

theorem callMemberChildren (cover : Parse c .CoverCallExpressionAndAsyncArrowHead args ts) :
    (root (callMemberParse cover)).children = (root cover).children := by
  cases cover with
  | call _ _ _ _ next => cases next; rfl

/-- Only relabel identical productions. A parenthesized expression
requires exactly the non-comma, non-rest alternative. Arrow heads,
await-using heads and assignment patterns still need separate parses. -/
def equivalentChildren (nt : NT) (xs : List Node) : List Node :=
  match nt, xs with
  | .PrimaryExpression, [.production .CoverParenthesizedExpressionAndArrowParameterList ts env
      [lp,e,rp]] =>
    if terminal lp [40] && e.symbol == some .Expression && terminal rp [41] then
      [.production .ParenthesizedExpression ts env [lp,e,rp]]
    else xs
  | .CallExpression, [.production .CoverCallExpressionAndAsyncArrowHead ts env body] =>
    [.production .CallMemberExpression ts env body]
  | .UnaryExpression, [.production .CoverAwaitExpressionAndAwaitUsingDeclarationHead ts env body] =>
    [.production .AwaitExpression ts env body]
  | _, _ => xs

end Supplemental

/-- View for a parser retaining the original names of equivalent productions.
Preserve the already matched children, their spans, and all virtual
punctuation. A false readiness test does not by itself prove failure. -/
def normalizeEquivalentCovers (tree : Node) : Node :=
  tree.fold fun node below =>
    match node with
    | .production nt ts env _ => .production nt ts env (Supplemental.equivalentChildren nt below)
    | _ => node

theorem normalizeEquivalentCovers_span (tree : Node) :
    (normalizeEquivalentCovers tree).span = tree.span := by
  cases tree <;> rfl

namespace Supplemental

/-- The nonterminals with a supplemental request or with children that
`equivalentChildren` relabels. -/
inductive CoverKind where
  | none | primary | arrowParameters | call | asyncArrow | unary | awaitUsing | assignment
  | target | forInOf

def CoverKind.of : NT → CoverKind
  | .PrimaryExpression => .primary
  | .ArrowParameters => .arrowParameters
  | .CallExpression => .call
  | .AsyncArrowFunction => .asyncArrow
  | .UnaryExpression => .unary
  | .AwaitUsingDeclaration => .awaitUsing
  | .AssignmentExpression => .assignment
  | .DestructuringAssignmentTarget => .target
  | .ForInOfStatement => .forInOf
  | _ => .none

/-- `request` of a production, by the kind of its nonterminal. -/
def requestAt (nt : NT) (env : Env) (cs : List Node) : Option Request :=
  match CoverKind.of nt,cs with
  | .primary,[c] =>
    if c.symbol == some .CoverParenthesizedExpressionAndArrowParameterList then
      some ⟨0,c,.ParenthesizedExpression,arrowArgs env⟩ else none
  | .arrowParameters,[c] =>
    if c.symbol == some .CoverParenthesizedExpressionAndArrowParameterList then
      some ⟨0,c,.ArrowFormalParameters,arrowArgs env⟩ else none
  | .call,[c] =>
    if c.symbol == some .CoverCallExpressionAndAsyncArrowHead then
      some ⟨0,c,.CallMemberExpression,arrowArgs env⟩ else none
  | .asyncArrow,[c,_,_] =>
    if c.symbol == some .CoverCallExpressionAndAsyncArrowHead then
      some ⟨0,c,.AsyncArrowHead,[]⟩ else none
  | .unary,[c] =>
    if c.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      some ⟨0,c,.AwaitExpression,[if env .Yield then .on .Yield else .off .Yield]⟩ else none
  | .awaitUsing,[c,_,_] =>
    if c.symbol == some .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      some ⟨0,c,.AwaitUsingDeclarationHead,[]⟩ else none
  | .assignment,lhs :: rest => assignmentRequest .AssignmentExpression env [] lhs rest
  | .target,[lhs] => assignmentRequest .DestructuringAssignmentTarget env [] lhs []
  | .forInOf,[f,lp,lhs,op,rhs,rp,stmt] =>
    assignmentRequest .ForInOfStatement env [f,lp] lhs [op,rhs,rp,stmt]
  | .forInOf,[f,aw,lp,lhs,op,rhs,rp,stmt] =>
    assignmentRequest .ForInOfStatement env [f,aw,lp] lhs [op,rhs,rp,stmt]
  | _,_ => none

theorem requestAt_eq (nt : NT) (ts : Stream) (env : Env) (cs : List Node) :
    requestAt nt env cs = request (.production nt ts env cs) := by
  cases nt <;> first | rfl | skip
  all_goals
    rcases cs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

/-- `equivalentChildren`, by the kind of the nonterminal. -/
def relabelChildren (nt : NT) (xs : List Node) : List Node :=
  match CoverKind.of nt,xs with
  | .primary,[.production cnt ts env [lp,e,rp]] =>
    if cnt == .CoverParenthesizedExpressionAndArrowParameterList &&
        (terminal lp [40] && e.symbol == some .Expression && terminal rp [41]) then
      [.production .ParenthesizedExpression ts env [lp,e,rp]]
    else xs
  | .call,[.production cnt ts env body] =>
    if cnt == .CoverCallExpressionAndAsyncArrowHead then
      [.production .CallMemberExpression ts env body] else xs
  | .unary,[.production cnt ts env body] =>
    if cnt == .CoverAwaitExpressionAndAwaitUsingDeclarationHead then
      [.production .AwaitExpression ts env body] else xs
  | _,_ => xs

theorem relabelChildren_eq (nt : NT) (xs : List Node) :
    relabelChildren nt xs = equivalentChildren nt xs := by
  cases nt <;> first | rfl | skip
  all_goals
    rcases xs with _|⟨x,rest⟩
    · rfl
    rcases x with _|_|⟨cnt,_,_,body⟩ <;> try (rcases rest with _|⟨_,_⟩ <;> rfl)
    cases cnt <;> rcases rest with _|⟨_,_⟩ <;> try rfl
    all_goals rcases body with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> rfl

/-- The relabeled productions have no request of their own, so relabeling
does not change whether the children are fully refined. -/
theorem equivalentChildren_refined (nt : NT) (xs : List Node) :
    (equivalentChildren nt xs).map fullyRefined = xs.map fullyRefined := by
  unfold equivalentChildren
  split
  · split <;> rfl
  · rfl
  · rfl
  · rfl

end Supplemental

/-- One step of `runtimeCoversReady`: the node with its equivalent covers
relabeled (`normalizeEquivalentCovers`), whether that node is fully refined,
and whether the node itself is (as `fullyRefined` reads the children of a
token, which `normalizeEquivalentCovers` keeps). -/
def coversStep (node : Node) (below : List (Node × Bool × Bool)) : Node × Bool × Bool :=
  let original := (below.map (·.2.2)).all id
  match node with
  | .production nt ts env cs =>
    let kids := below.map Prod.fst
    (.production nt ts env (Supplemental.relabelChildren nt kids),
     (Supplemental.requestAt nt env (Supplemental.relabelChildren nt kids)).isNone &&
       (below.map (·.2.1)).all id,
     (Supplemental.requestAt nt env cs).isNone && original)
  | _ => (node,original,original)

/-- Whether a tree needs no supplemental parse once its equivalent covers are
relabeled: `fullyRefined (normalizeEquivalentCovers tree)` (`runtimeCoversReady_eq`),
computed in one pass that dispatches on small types. -/
def runtimeCoversReady (tree : Node) : Bool :=
  (tree.foldRec coversStep).2.1

theorem foldChildren_map (nodes : List Node) (step : Node → List α → α) :
    Node.foldChildren step nodes = nodes.map (Node.fold step) := by
  induction nodes with
  | nil => rfl
  | cons x xs ih => rw [Node.foldChildren,List.map_cons,ih]

theorem fold_coversStep (tree : Node) :
    tree.fold coversStep = (normalizeEquivalentCovers tree,
      fullyRefined (normalizeEquivalentCovers tree),fullyRefined tree) := by
  induction tree using Node.rec (motive_2 := fun xs => ∀ x ∈ xs, x.fold coversStep =
      (normalizeEquivalentCovers x,fullyRefined (normalizeEquivalentCovers x),fullyRefined x)) with
  | terminal => rfl
  | token nt t cs ih =>
    have below : (cs.map (Node.fold coversStep)).map (·.2.2) = cs.map fullyRefined := by
      rw [List.map_map]; exact List.map_congr_left (fun x mem => by simp [ih x mem])
    have norm : normalizeEquivalentCovers (.token nt t cs) = .token nt t cs := by
      rw [normalizeEquivalentCovers,Node.fold]
    have refined : fullyRefined (.token nt t cs) = (cs.map fullyRefined).all id := by
      rw [fullyRefined,Node.fold,foldChildren_map]; rfl
    rw [norm,refined,Node.fold,foldChildren_map]
    simp only [coversStep,below]
  | production nt ts env cs ih =>
    have fst : (cs.map (Node.fold coversStep)).map Prod.fst = cs.map normalizeEquivalentCovers := by
      rw [List.map_map]; exact List.map_congr_left (fun x mem => by simp [ih x mem])
    have mid : (cs.map (Node.fold coversStep)).map (·.2.1) =
        (cs.map normalizeEquivalentCovers).map fullyRefined := by
      rw [List.map_map,List.map_map]; exact List.map_congr_left (fun x mem => by simp [ih x mem])
    have snd : (cs.map (Node.fold coversStep)).map (·.2.2) = cs.map fullyRefined := by
      rw [List.map_map]; exact List.map_congr_left (fun x mem => by simp [ih x mem])
    have norm : normalizeEquivalentCovers (.production nt ts env cs) =
        .production nt ts env (Supplemental.equivalentChildren nt (cs.map normalizeEquivalentCovers)) := by
      rw [normalizeEquivalentCovers,Node.fold,foldChildren_map]; rfl
    have refined (xs : List Node) : fullyRefined (.production nt ts env xs) =
        ((Supplemental.request (.production nt ts env xs)).isNone && (xs.map fullyRefined).all id) := by
      rw [fullyRefined,Node.fold,foldChildren_map]; rfl
    rw [norm,refined,refined,Supplemental.equivalentChildren_refined,Node.fold,foldChildren_map]
    simp only [coversStep,fst,mid,snd,Supplemental.relabelChildren_eq,
      Supplemental.requestAt_eq nt ts]
  | nil => rename_i h; cases h
  | cons x xs ihx ihxs =>
    rename_i y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ihx
    · exact ihxs y mem

theorem runtimeCoversReady_eq (tree : Node) :
    runtimeCoversReady tree = fullyRefined (normalizeEquivalentCovers tree) := by
  rw [runtimeCoversReady,Node.foldRec_eq,fold_coversStep]

theorem RefinesChildren.refl (c : Config) (xs : List Node) : RefinesChildren c xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons .unchanged ih

theorem Refines.production_inv {c : Config} {nt : NT} {ts : Stream} {ρ : Env}
    {xs : List Node} {y : Node} (step : Refines c (.production nt ts ρ xs) y) :
    ∃ ys, y = .production nt ts ρ ys := by
  cases step <;> exact ⟨_,rfl⟩

theorem RefinesChildren.cons_inv {c : Config} {x : Node} {xs ys : List Node}
    (r : RefinesChildren c (x :: xs) ys) :
    ∃ y rest, ys = y :: rest ∧ Refines c x y ∧ RefinesChildren c xs rest := by
  cases r with
  | cons h t => exact ⟨_,_,rfl,h,t⟩

end Ecma262.Grammar
