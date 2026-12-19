module

public import Ecma262.Grammar.ExpressionErrors
public import Ecma262.Grammar.JSONScript.Source
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.JSONScript
open ExpressionErrors Supplemental

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The lexical derivation and the surrounding Script contain no
RegularExpressionLiteral tokens. Its additional validity obligation
in ValidExpressions will therefore be vacuous. -/
def noRegExp (root : Node) : Prop :=
  root.fold (α := Prop) fun node below =>
    node.symbol ≠ some .RegularExpressionLiteral ∧ ∀ p ∈ below, p

def checkNode (mode : Bool) (node : Node) : ModuleResult Unit := do
  unless validExpressionNode mode false false node do throw .syntaxError
  checkPrimary mode false true node

/-- Properties carried along a derivation. In particular the wrapper
parentheses prevent even a string spelling "use strict" from becoming
a directive. -/
structure Certificate (n : Node) : Prop where
  refined : fullyRefined n = true
  stable : normalizeEquivalentCovers n = n
  prologue : prologueCandidates n = [none]
  visit : forEachWithMode false n checkNode = .ok ()
  regular : noRegExp n
  source : SourceOnly n

def unchanged : Node → Prop
  | .production nt _ _ children => equivalentChildren nt children = children
  | _ => True

/-- Local facts for lifting the certificate from every child. -/
structure Local (n : Node) : Prop where
  refined : request n = none
  stable : unchanged n
  mode : StrictMode.mode false n = false
  ordinary : n.symbol ≠ some .AsyncArrowFunction
  code : ∀ nt, n.symbol = some nt → ∀ child, StrictMode.functionCode nt child = false
  expr : checkNode false n = .ok ()
  regular : n.symbol ≠ some .RegularExpressionLiteral
  source : LocalSource n

def Ready (nodes : List Node) : Prop := ∀ n ∈ nodes, Certificate n

namespace Certificate

theorem sloppy (h : Certificate n) : hasUseStrictDirective n = false := by
  rw [hasUseStrictDirective,directivePrologue,h.prologue]
  rfl

theorem configured (h : Certificate n) (cfg : Config)
    (script : cfg.moduleGoal = false) (initial : cfg.strict = false) :
    ExpressionErrors.check cfg false true n = .ok () := by
  unfold ExpressionErrors.check
  simp only [h.stable,h.refined,h.sloppy,script,initial,↓reduceIte]
  exact h.visit

theorem checked (h : Certificate n) : check {} false true n = .ok () :=
  h.configured {} rfl rfl

theorem no_regexp (h : noRegExp n) (c : Config) :
    n.fold (α := Prop) (fun node below =>
      match node with
      | .token .RegularExpressionLiteral .. => RegExp.isValidRegularExpressionLiteral c.annexB node
      | _ => ∀ p ∈ below, p) := by
  induction n using childrenInduction with
  | step n ih =>
    have kids (m : Node) (mem : m ∈ n.children) : noRegExp m := by
      cases n <;> simp only [Node.children,noRegExp,Node.fold,fold_children] at h mem
      · contradiction
      all_goals exact h.2 _ (List.mem_map.mpr ⟨m,mem,rfl⟩)
    have localOk : n.symbol ≠ some .RegularExpressionLiteral := by
      cases n <;> exact h.1
    cases n with
    | terminal => simp [Node.fold]
    | production =>
      simp only [Node.fold,fold_children]
      intro p mem
      obtain ⟨m,inList,rfl⟩ := List.mem_map.mp mem
      exact ih _ inList (kids _ inList)
    | token =>
      rw [Node.fold,fold_children]
      split
      · exfalso; apply localOk; simp_all [Node.symbol]
      intro p mem
      obtain ⟨m,inList,rfl⟩ := List.mem_map.mp mem
      exact ih _ inList (kids _ inList)

theorem valid_configured (h : Certificate n) (cfg : Config)
    (script : cfg.moduleGoal = false) (initial : cfg.strict = false) :
    ValidExpressions cfg false true n :=
  ⟨h.configured cfg script initial,Certificate.no_regexp h.regular _⟩

theorem valid (h : Certificate n) : ValidExpressions {} false true n :=
  h.valid_configured {} rfl rfl

private theorem stable_node (ok : Local n) (children : Ready n.children) :
    normalizeEquivalentCovers n = n := by
  cases n with
  | terminal | token => rfl
  | production nt ts env kids =>
    have mapped : kids.map normalizeEquivalentCovers = kids := by
      calc
        _ = kids.map id := List.map_congr_left (fun x mem => (children x mem).stable)
        _ = _ := List.map_id _
    unfold normalizeEquivalentCovers at *
    rw [Node.fold,fold_children,mapped]
    exact congrArg (Node.production nt ts env) ok.stable

private theorem regular_node (ok : Local n) (children : Ready n.children) :
    noRegExp n := by
  cases n <;> rw [noRegExp, Node.fold] <;> refine ⟨ok.regular,?_⟩
  · simp
  all_goals
    rw [fold_children]
    intro p mem
    obtain ⟨x,xin,rfl⟩ := List.mem_map.mp mem
    exact (children x xin).regular

private def walk (node : Node) (below : List (Bool → Bool → ModuleResult Unit))
    (outer pending : Bool) : ModuleResult Unit := do
  let strict := StrictMode.mode outer node
  checkNode strict node
  for (child, visit) in node.children.zip below do
    visit (strict || StrictMode.childStrict pending node child)
      (if strict then false else StrictMode.pendingArrow node child)

private theorem visit_node (ok : Local n) (children : Ready n.children) :
    forEachWithMode false n checkNode = .ok () := by
  have mode (child : Node) : StrictMode.childStrict false n child = false ∧
      StrictMode.pendingArrow n child = false := by
    have code : StrictMode.entersStrictFunction n child = false := by
      unfold StrictMode.entersStrictFunction
      cases h : n.symbol with
      | none => rfl
      | some nt => cases child.symbol <;> simp [ok.code nt h]
    simp [StrictMode.childStrict,code,StrictMode.pendingArrow,ok.ordinary]
  have visit (xs : List Node) (ready : Ready xs) :
      (do
        for (child, run) in xs.zip (xs.map (Node.fold walk)) do
          run (false || StrictMode.childStrict false n child)
            (if false then false else StrictMode.pendingArrow n child) : ModuleResult Unit) =
        .ok () := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have sub : x.fold walk false false = .ok () := (ready x (.head _)).visit
      have tail := ih (fun m mem => ready m (.tail _ mem))
      simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons,(mode x).1,(mode x).2,
        Bool.false_or,Bool.false_eq_true,↓reduceIte,sub]
      exact tail
  change n.fold walk false false = _
  have shape : n.fold walk = walk n (n.children.map (Node.fold walk)) := by
    cases n <;> simp only [Node.fold,Node.children,fold_children,List.map_nil]
  rw [shape]
  unfold walk
  simp only [ok.mode,ok.expr]
  exact visit _ children

theorem lift (ok : Local n) (children : Ready n.children)
    (prologue : prologueCandidates n = [none]) : Certificate n :=
  ⟨(complete_iff _).mpr ⟨ok.refined,fun m mem => (children m mem).refined⟩,
    stable_node ok children,prologue,visit_node ok children,regular_node ok children,
    .lift ok.source (fun m mem => (children m mem).source)⟩

theorem terminal (ts : Stream) : Certificate (.terminal ts) := by
  exact lift ⟨rfl,trivial,rfl,by intro h; contradiction,by intros; contradiction,rfl,
    by intro h; contradiction,rfl⟩ (by simp [Ready,Node.children]) rfl

end Certificate
end Ecma262.Grammar.JSONScript
