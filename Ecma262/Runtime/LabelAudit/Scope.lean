module

public import Ecma262.Runtime.LabelAudit.Paths
public import Ecma262.Runtime.StrictMode.Traversal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LabelAudit
open Grammar Labels Grammar.SourceCode Grammar.StrictMode
open AnnexC (occurrence checked_at sequence_ok)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The four nonempty code-body frontiers that check label targets.
Generator and async bodies eventually invoke FunctionBody. -/
inductive Boundary : Option NT → Prop
  | script : Boundary (some .ScriptBody)
  | moduleCode : Boundary (some .ModuleBody)
  | function : Boundary (some .FunctionBody)
  | staticBlock : Boundary (some .ClassStaticBlockBody)

variable {tree node : Node} {cfg : Config} {entry : Entry} {features : Features}
    {path : List Nat} {modeAt : Bool}

theorem clean_at (ready : fullyRefined tree = true)
    (valid : checkTreeMode cfg features tree json = .ok ())
    (found : occurrence tree path = some node)
    (query : atPath (cfg.strict || cfg.moduleGoal || hasUseStrictDirective tree) tree path =
      some modeAt)
    (boundary : Boundary node.symbol) : Clean {cfg with strict := modeAt} node := by
  have stable := Supplemental.normalize_complete ready
  unfold checkTreeMode at valid
  simp only [stable,ready,ite_true] at valid
  rw [sequence_ok,sequence_ok] at valid
  have stmts := valid.2.1
  unfold validStatements at stmts
  simp only [stable,ready,ite_true] at stmts
  have here := checked_at stmts found query
  rw [sequence_ok] at here
  have labels := here.2
  apply (clean_iff _ _).mp
  generalize node.symbol = tag at boundary labels
  cases boundary <;> dsimp only at labels <;> split at labels <;> first | assumption | (split at labels <;> contradiction)

/-- No label, loop or switch outside a function or class static block
can justify an inner jump. Apply at any nested occurrence. All five
checks start in the empty scope, at the actual strictness of the node. -/
theorem accepted_at (accepted : Accepted entry features text tree)
    (found : occurrence tree path = some node)
    (query : isStrict entry.origin tree path = some modeAt)
    (boundary : Boundary node.symbol) :
    Clean {entry.config features with strict := modeAt} node := by
  have passes := accepted.errors
  unfold check checkMode at passes
  rw [sequence_ok] at passes
  have check := clean_at (modeAt := modeAt) accepted.parsed.complete passes.1 found
  simp only [Ecma262.Runtime.AnnexC.entry_strict] at check
  exact check query boundary

theorem dynamic_at {kind : DynamicKind} {params : List JSString} {source : DynamicSource kind params body}
    (accepted : DynamicAccepted features source p b expr)
    (site : AnnexC.ParameterSite p b expr)
    (whereIn : tree = p ∨ tree = b)
    (found : occurrence tree path = some node)
    (query : atPath ((dynamicConfig features b).strict ||
      (dynamicConfig features b).moduleGoal || hasUseStrictDirective tree) tree path = some modeAt)
    (boundary : Boundary node.symbol) :
    Clean {dynamicConfig features b with strict := modeAt} node := by
  rcases whereIn with rfl|rfl
  · exact clean_at accepted.parameterParse.complete (AnnexC.parameterCheck accepted site) found query boundary
  · exact clean_at accepted.bodyParse.complete accepted.bodyValid found query boundary

/-- A reachable descendant and its inherited label scope. -/
inductive Reach (q : Check) : Scope → Node → Scope → Node → Prop
  | root : Reach q s n s n
  | step (chain : Reach q origin baseTree outer parent)
      (through : route q outer parent = .next inner) (member : child ∈ parent.children) :
      Reach q origin baseTree inner child

variable {q : Check} {s : Scope}

theorem Clean.descendant (ok : Clean cfg tree)
    (relevant : q ∈ [Check.duplicates,.breaks,.continues,.nesting,.syntax cfg])
    (seen : Reach q {} tree s node) : ∀ path, ¬Violation q s node path := by
  induction seen with
  | root => exact ok _ relevant
  | step _ through member ih =>
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp member
    exact fun _ bad => ih _ (.descend through atIndex bad)

theorem Clean.fresh (ok : Clean cfg tree) (seen : Reach .duplicates {} tree s node)
    (tag : node.symbol = some .LabelledStatement)
    (label : node.children.find? (·.symbol == some .LabelIdentifier) = some idNode)
    (value : identifierStringValue idNode = some name) : name ∉ s.active := by
  intro mem
  apply ok.descendant (by simp) seen []
  exact .here (by simp [route,tag,label,badLabel,value,mem])

theorem Clean.breakTarget (ok : Clean cfg tree) (seen : Reach .breaks {} tree s node)
    (tag : node.symbol = some .BreakStatement)
    (label : node.children.find? (·.symbol == some .LabelIdentifier) = some idNode)
    (value : identifierStringValue idNode = some name) : name ∈ s.active := by
  apply Classical.byContradiction
  intro absent
  apply ok.descendant (by simp) seen []
  exact .here (by simp [route,tag,jump,Scope.project,label,value,absent])

theorem Clean.continueTarget (ok : Clean cfg tree) (seen : Reach .continues {} tree s node)
    (tag : node.symbol = some .ContinueStatement)
    (label : node.children.find? (·.symbol == some .LabelIdentifier) = some idNode)
    (value : identifierStringValue idNode = some name) : name ∈ s.iterations := by
  apply Classical.byContradiction
  intro absent
  apply ok.descendant (by simp) seen []
  exact .here (by simp [route,tag,jump,Scope.project,label,value,absent])

theorem Clean.continueNested (ok : Clean cfg tree) (seen : Reach .nesting {} tree s node)
    (tag : node.symbol = some .ContinueStatement) : s.loop = true := by
  cases active : s.loop
  · exact False.elim (ok.descendant (by simp) seen []
      (.here (by simp [route,tag,jump,Scope.project,active])))
  · rfl

theorem Clean.breakNested (ok : Clean cfg tree) (seen : Reach .nesting {} tree s node)
    (tag : node.symbol = some .BreakStatement)
    (bare : node.children.find? (·.symbol == some .LabelIdentifier) = none) :
    s.loop = true ∨ s.switch = true := by
  cases active : s.loop
  · cases inside : s.switch
    · exact False.elim (ok.descendant (by simp) seen []
        (.here (by simp [route,tag,jump,Scope.project,active,inside,bare])))
    · exact .inr rfl
  · exact .inl rfl

end Ecma262.Runtime.LabelAudit
