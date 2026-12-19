module

public import Ecma262.Runtime.LabelAudit.LongParse
public import Ecma262.Runtime.LabelAudit.Identifier
public import Ecma262.Runtime.LabelAudit.Paths
public import Ecma262.Grammar.SourceCode

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit.Long
open Grammar Grammar.SourceCode

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

theorem decoded (n : Nat) : identifierCodePoints (label n) = some (letters n) := by
  let layer := fun ps : Option Source => (do return (← [ps].mapM id).flatten : Option Source)
  unfold label
  rw [JSONScript.Build.root_parse]
  change layer (layer (layer (identifierCodePoints ((build n).node _ [])))) = _
  rw [(lexeme _ _ _).1]
  simp [layer]

theorem valid (n : Nat) (large : 10 < n+1) (strict moduleGoal : Bool) :
    validIdentifier strict moduleGoal (label n) = true := by
  have len : 10 < ((letters n).map Fin.val).length := by simpa [letters,suffix]
  obtain ⟨ok,strictOk⟩ := IdentifierReference.not_reserved _ len
  have short (s : List Nat) (h : s.length ≤ 10) : (List.map Fin.val (letters n) == s) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro same
    rw [same] at len
    omega
  have read := decoded n
  unfold label identifier at *
  simp [validIdentifier,read,ok,strictOk,short _ (by decide : [121,105,101,108,100].length ≤ 10),
    short _ (by decide : [97,119,97,105,116].length ≤ 10)]

theorem overflow (n : Nat) (large : 2^53 ≤ n+1) : identifierStringValue (label n) = none := by
  rw [identifierStringValue,decoded]
  change fromUnits ((letters n).flatMap UTF16.encode) = _
  exact dite_eq_right (by rw [width];exact Nat.not_lt.mpr large)

private def checkAt (web strict : Bool) (node : Node) : ModuleResult Unit := do
  unless validExpressionNode strict false web node do throw .syntaxError
  ExpressionErrors.checkPrimary strict false false node

private def visit (web : Bool) (node : Node) (below : List (Bool → Bool → ModuleResult Unit))
    (outer pending : Bool) : ModuleResult Unit := do
  let strict := StrictMode.mode outer node
  checkAt web strict node
  for (child, walk) in node.children.zip below do
    walk (strict || StrictMode.childStrict pending node child)
      (if strict then false else StrictMode.pendingArrow node child)

private def Fails (node : Node) : Prop :=
  ∀ web outer pending, node.fold (visit web) outer pending = .error .stringLimit

private theorem first (fails : Fails child)
    (tag : nt = .Script ∨ nt = .ScriptBody ∨ nt = .StatementList ∨ nt = .StatementListItem ∨
        nt = .Statement ∨ nt = .LabelledStatement) :
    Fails (.production nt ts ρ (child::rest)) := by
  intro web a b
  rw [Node.fold,Node.foldChildren,visit]
  simp only [Node.children,List.zip_cons_cons,List.forIn_cons]
  rcases tag with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold Fails at fails; simp only [fails];rfl

private theorem label_failure (n : Nat) (large : 2^53 ≤ n+1) : Fails (label n) := by
  intro web a b
  let strict := StrictMode.mode a (label n)
  let check := ExpressionErrors.checkPrimary strict false false (label n)
  have invalid : check = .error .stringLimit := by
    change (do
      unless validIdentifier strict false (label n) do throw .syntaxError
      unless (identifierStringValue (label n)).isSome do throw .stringLimit :
        ModuleResult Unit) = _
    rw [valid n (by omega), overflow n large]
    rfl
  unfold label identifier
  rw [Node.fold]
  rw [visit,Supplemental.fold_children]
  change (do
    check
    for (child, walk) in (label n).children.zip ((label n).children.map (Node.fold (visit web))) do
      walk (strict || StrictMode.childStrict b (label n) child)
        (if strict then false else StrictMode.pendingArrow (label n) child) : ModuleResult Unit) = _
  rw [invalid]
  rfl

theorem check (n : Nat) (large : 2^53 ≤ n+1) (f : Features) :
    SourceCode.check .script f (tree n) = .error .stringLimit := by
  have failure : Fails (tree n) := by
    unfold tree wrap
    iterate 6 apply first (tag := by simp)
    exact label_failure n large
  have stable := Supplemental.normalize_complete (ready n)
  let c := {Entry.config .script f with strict := (Entry.origin .script).initial (tree n)}
  have errors : ExpressionErrors.check c f.callTargets false (tree n) = .error .stringLimit := by
    unfold ExpressionErrors.check
    simp only [stable,ready,ite_true]
    exact failure _ _ _
  unfold SourceCode.check checkMode checkTreeMode
  simp only [stable,ready,ite_true]
  rw [errors]
  rfl

/-- A complete source example at every oversized width. All characters
are valid, the actual token is maximal, and the whole Script has a
fully refined parse. Checking stops at the unavailable StringValue,
before trying to populate the set of active labels. -/
theorem limit (size : Nat) (large : 2^53 ≤ size) (features : Features) :
    ∃ n, ((letters n).flatMap UTF16.encode).length = size ∧
      ASI.RefinedText {} .Script [] (source n) (tree n) ∧
      (∀ strict moduleGoal, validIdentifier strict moduleGoal (label n) = true) ∧
      identifierStringValue (label n) = none ∧
      SourceCode.check .script features (tree n) = .error .stringLimit := by
  refine ⟨size-1,?_,parsed _ (by omega),valid _ (by omega),overflow _ (by omega),check _ (by omega) _⟩
  rw [width]
  omega

open ScriptSyntax

theorem label_error (n : Nat) (large : 2^53 ≤ n+1) :
    labelError (tree n) = .stringLimit := by
  have big : StatementErrors.oversizedLabel (label n) = true := by
    change ((identifierCodePoints (label n)).isSome &&
      (identifierStringValue (label n)).isNone) = true
    rw [decoded,overflow n large]
    rfl
  unfold labelError
  let one := fun (x : Bool) => x || false
  change (if one (one (one (one (one (one (StatementErrors.oversizedLabel (label n))))))) then
    Syntax.Gap.stringLimit else .syntaxError) = _
  rw [big]
  rfl

theorem label_guard (n : Nat) (large : 2^53 ≤ n+1) (cfg : Config) :
    validLabelsFor cfg (tree n) = false := by
  have dup : containsDuplicateLabels (tree n) [] = true := by
    let one := fun (x : Bool) => x || false
    let visit := Node.production .LabelledStatement (tokens n) outer [label n,.terminal [colon],item]
    change one (one (one (one (one (Grammar.Labels.inspect .duplicates visit {}))))) = true
    have fail : Grammar.Labels.inspect .duplicates visit {} = true := by
      have bad : route .duplicates {} visit = .stop true := by
        have missing := overflow n large
        unfold visit
        unfold label identifier at missing ⊢
        simp [route,Node.children,Node.symbol,Grammar.Labels.badLabel,missing]
      exact (inspect_iff .duplicates {} visit).mpr ⟨[],.here bad⟩
    rw [fail]
    rfl
  simp [validLabelsFor,validLabels,dup]

theorem standalone (n : Nat) (large : 2^53 ≤ n+1) (r : Realm) (opts : Options) (cfg : Config) :
    translatedScript r opts cfg (tree n) = .error .stringLimit := by
  unfold translatedScript
  simp only [label_guard n large,label_error n large]
  rfl

end Ecma262.Runtime.LabelAudit.Long
