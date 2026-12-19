module

public import Ecma262.Grammar.JSONScript.Projection
public import Ecma262.Grammar.SupplementalFailure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.JSONScript.Projection

open Runtime.JSON Complete
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {c : Config} {choice : NumericText.Choice} {ts : Stream}

namespace Wrapper
variable {guard : Prop}

/-- Preserve the parent production, span and arguments. The one change
within the wrapper is the required ParenthesizedExpression replacement. -/
def Refined (guard : Prop) (choice : NumericText.Choice) (b : Build c nt ts) (answer : Script.Piece) : Prop :=
  ∀ ρ tail, ∃ children,
    FullyRefines c (b.node ρ tail) (.production nt ts ρ children) ∧
    (guard → Certificate (.production nt ts ρ children)) ∧
    ∀ par prior, found choice (.production nt ts ρ children) par prior = some answer

theorem lift_single {child : Node}
    (inner : FullyRefines c child (.production nt xs env kids))
    (ready : Supplemental.request (.production goal ts ρ [.production nt xs env kids]) = none) :
    FullyRefines c (.production goal ts ρ [child]) (.production goal ts ρ [.production nt xs env kids]) := by
  refine ⟨.production (.cons inner.refines .nil), (Supplemental.complete_iff _).mpr ⟨ready,?_⟩⟩
  simpa [Node.children] using inner.complete

theorem lift {b : Build c nt ts} {rule : Rule.mk [] [.call nt args] .always ∈ productions c goal}
    (skip : ignored goal = true)
    (ready : ∀ ρ env kids, Local (.production goal ts ρ [.production nt ts env kids]) ∧
      (prologueCandidates (.production nt ts env kids) = [none] →
        prologueCandidates (.production goal ts ρ [.production nt ts env kids]) = [none]))
    (ok : Refined guard choice b answer) : Refined guard choice (Build.chain rule b) answer := by
  intro ρ tail
  obtain ⟨kids,ref,cert,route⟩ := ok (bindArgs c ρ args) tail
  rw [Build.chain_node]
  refine ⟨_,lift_single ref (ready _ _ _).1.refined,?_,?_⟩
  · intro valid
    exact Certificate.lift (ready _ _ _).1 (cons (cert valid) (by simp [Ready]))
      ((ready _ _ _).2 (cert valid).prologue)
  intro par prior
  rw [only skip,route]

theorem unary_lift {b : Build c .PrimaryExpression ts} (ok : Refined guard choice b answer) :
    Refined guard choice b.unary answer := by
  have up {b : Build c .UpdateExpression ts} {args : List Argument}
      {rule : Rule.mk [] [.call .UpdateExpression args] .always ∈ productions c .UnaryExpression}
      (ready : Refined guard choice b answer) : Refined guard choice (Build.chain rule b) answer := by
    intro ρ tail
    obtain ⟨kids,ref,cert,route⟩ := ready (bindArgs c ρ args) tail
    rw [Build.chain_node]
    refine ⟨_,lift_single ref rfl,?_,?_⟩
    · intro valid
      exact Certificate.lift (by certify_json_local) (cons (cert valid) (by simp [Ready])) rfl
    intro par prior
    rw [unary,route]
  unfold Build.unary
  apply up
  iterate 4 apply lift rfl (by intros; constructor; certify_json_local; intro h; first | rfl | exact h)
  exact ok

theorem assignment_lift {b : Build c .UnaryExpression ts} (ok : Refined guard choice b answer) :
    Refined guard choice b.assignment answer := by
  unfold Build.assignment
  iterate 14 apply lift rfl (by intros; constructor; certify_json_local; intro h; first | rfl | exact h)
  exact ok

theorem parenthesized {lp rp : Token} {left : lp.text.map Fin.val = [40]}
    {right : rp.text.map Fin.val = [41]} {b : Build c .Expression ts}
    (ok : Reaches choice b answer) (complete : ∀ ρ tail, fullyRefined (b.node ρ tail) = true)
    (ρ : Env) (tail : Stream) :
    fullyRefined ((b.parenthesized left right).node ρ tail) = true ∧
      ∀ par prior, found choice ((b.parenthesized left right).node ρ tail) par prior = some answer := by
  simp only [Build.node,Build.parenthesized]
  rw [forest_mpr (by simp),forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest]
  constructor
  · apply (Supplemental.complete_iff _).mpr
    refine ⟨rfl,?_⟩
    simp [Node.children,complete,show ∀ xs, fullyRefined (.terminal xs) = true from fun _ => rfl]
  intro par prior
  let env := bindArgs c ρ [.on .In,.pass .Yield,.pass .Await]
  obtain ⟨rows,shape⟩ := expression_head b env (rp :: tail)
  specialize ok env (rp :: tail) prior
  unfold found at *
  rw [shape] at ok
  change (find (([(_,par)] :: Script.mergeLevels [[(.terminal [lp],false)]]
    (Script.mergeLevels (levels (b.node env (rp :: tail)) false)
      (Script.mergeLevels [[(.terminal [rp],false)]] []))).flatten) prior).bind _ = _
  rw [shape]
  simp only [Script.mergeLevels,List.flatten_cons,List.cons_append,List.nil_append,merge_nil]
  simp [find,step,Build.node,Node.symbol] at ok ⊢
  exact ok

theorem grouping {lp rp : Token} {left : lp.text.map Fin.val = [40]}
    {right : rp.text.map Fin.val = [41]} {b : Build c .Expression ts}
    (ok : Reaches choice b answer) (complete : ∀ ρ tail, fullyRefined (b.node ρ tail) = true) :
    Refined (Complete b) choice (b.cover left right).grouping answer := by
  intro ρ tail
  unfold Build.grouping
  erw [Build.chain_node]
  let p := (b.parenthesized left right).parse (arrowArgs ρ)
  have sub := parenthesized (left := left) (right := right) ok complete
    (bindArgs c (fun _ => false) (arrowArgs ρ)) []
  have projected : fullyRefined (root p) = true ∧
      ∀ par prior, found choice (root p) par prior = some answer := by
    unfold p
    rw [Build.root_parse]
    exact sub
  refine ⟨[root p],⟨.grouping _ rfl p .unchanged,?_⟩,?_,?_⟩
  · apply (Supplemental.complete_iff _).mpr
    constructor
    · unfold p
      rw [Build.root_parse]
      rfl
    · simpa [Node.children] using projected.1
  · intro valid
    unfold p
    rw [Build.root_parse]
    apply Certificate.lift (by certify_json_local) _ rfl
    refine cons ?_ (by simp [Ready])
    simp only [Build.node,Build.parenthesized]
    rw [forest_mpr (by simp),forest_mpr (by simp)]
    simp only [Derivation.forest,Build.call_forest,Build.node]
    exact Certificate.lift (by certify_json_local)
      (cons (.terminal _) (cons (valid _ _) (cons (.terminal _) (by simp [Ready])))) rfl
  · intro par prior
    rw [only (nt := .PrimaryExpression) rfl,projected.2]

theorem statement {lp semi : Token} {left : lp.text.map Fin.val = [40]}
    {last : semi.text.map Fin.val = [59]} {b : Build c .Expression (lp :: ts)}
    (nonempty : ts ≠ [])
    (ok : Refined guard choice b answer) : Refined guard choice (b.statement left last) answer := by
  intro ρ tail
  simp only [Build.node,Build.statement]
  rw [forest_mpr (by simp),forest_mpr (by simp)]
  simp only [Derivation.forest,Build.call_forest]
  let env := bindArgs c ρ [.on .In,.pass .Yield,.pass .Await]
  obtain ⟨kids,ref,cert,route⟩ := ok env (semi :: tail)
  let child := Node.production .Expression (lp :: ts) env kids
  refine ⟨[child,.terminal [semi]],⟨.production (.cons ref.refines (.cons .unchanged .nil)),?_⟩,?_,?_⟩
  · apply (Supplemental.complete_iff _).mpr
    refine ⟨rfl,?_⟩
    simp [Node.children,child,ref.complete,show fullyRefined (.terminal [semi]) = true from rfl]
  · intro valid
    unfold child
    refine Certificate.lift (by certify_json_local)
      (cons (cert valid) (cons (.terminal _) (by simp [Ready]))) ?_
    cases ts with
    | nil => contradiction
    | cons => rfl
  intro par prior
  obtain ⟨rows,shape⟩ : ∃ rows, levels child false = [(child,false)] :: rows := by
    simp only [child,levels,Node.fold]
    exact ⟨_,rfl⟩
  specialize route false prior
  change found choice child false prior = _ at route
  unfold found at *
  rw [shape] at route
  change (find (([(_,par)] :: Script.mergeLevels (levels child false)
    (Script.mergeLevels [[(.terminal [semi],false)]] [])).flatten) prior).bind _ = _
  rw [shape]
  simp only [Script.mergeLevels,List.flatten_cons,List.cons_append,List.nil_append,merge_nil]
  simp [find,step,child,Node.symbol] at route ⊢
  exact route

theorem script {b : Build c .ExpressionStatement ts} (ok : Refined guard choice b answer) :
    Refined guard choice b.script answer := by
  intro ρ tail
  simp only [Build.script,Build.node]
  simp only [Derivation.forest,Build.call_forest]
  let s : Build c .Statement ts := Build.chain (.tail _ (.tail _ (.tail _ (.head _)))) b
  let item : Build c .StatementListItem ts := Build.chain (.head _) s
  let items : Build c .StatementList ts := Build.chain (.head _) item
  let body : Build c .ScriptBody ts := Build.chain (.head _) items
  have lifted : Refined guard choice body answer := by
    unfold body items item s
    iterate 4 apply lift rfl (by intros; constructor; certify_json_local; intro h; first | rfl | exact h)
    exact ok
  obtain ⟨kids,ref,cert,route⟩ := lifted (bindArgs c ρ []) tail
  refine ⟨_,lift_single ref rfl,?_,?_⟩
  · intro valid
    exact Certificate.lift (by certify_json_local) (cons (cert valid) (by simp [Ready]))
      (cert valid).prologue
  intro par prior
  rw [only (nt := .Script) rfl,route]

end Wrapper

/-- The supplemental parse replaces precisely the parenthesized cover.
The raw and fully refined Script select the same JSON value. -/
private theorem wrap_guarded {lp rp semi : Token} (left : lp.text.map Fin.val = [40])
    (right : rp.text.map Fin.val = [41]) (last : semi.text.map Fin.val = [59])
    {b : Build c .AssignmentExpression ts} (ok : Reaches choice b (.value tree))
    (complete : ∀ ρ tail, fullyRefined (b.node ρ tail) = true) :
    ∃ (p : Parse c .Script [] (lp :: (ts ++ [rp,semi]))) (new : Node),
      FullyRefines c (root p) new ∧ Script.project choice (root p) = some tree ∧
        Script.project choice new = some tree ∧
          (Complete b → Certificate new) := by
  have castResult (xs ys : Stream) (eq : xs = ys)
      (result : ∃ (p : Parse c .Script [] xs) (new : Node),
        FullyRefines c (root p) new ∧ Script.project choice (root p) = some tree ∧
        Script.project choice new = some tree ∧
          (Complete b → Certificate new)) :
      ∃ (p : Parse c .Script [] ys) (new : Node),
        FullyRefines c (root p) new ∧ Script.project choice (root p) = some tree ∧
        Script.project choice new = some tree ∧
          (Complete b → Certificate new) := by cases eq; exact result
  apply castResult (lp :: ((ts ++ [rp]) ++ [semi])) _ (by simp)
  let grouped := (b.expression.cover left right).grouping
  let script := (grouped.unary.assignment.expression.statement left last).script
  have inner : Reaches choice b.expression (.value tree) := transfer rfl ok
  have ready : ∀ ρ tail, fullyRefined (b.expression.node ρ tail) = true := by
    intro ρ tail
    unfold Build.expression
    erw [Build.chain_node]
    apply (Supplemental.complete_iff _).mpr
    refine ⟨rfl,?_⟩
    simp [Node.children,complete]
  have both : Wrapper.Refined (Complete b.expression) choice script (.value tree) := by
    apply Wrapper.script
    apply Wrapper.statement (by simp)
    unfold Build.expression
    apply Wrapper.lift rfl (by intros; constructor; certify_json_local; intro h; first | rfl | exact h)
    apply Wrapper.assignment_lift
    apply Wrapper.unary_lift
    exact Wrapper.grouping inner ready
  have raw : Reaches choice script (.value tree) := by
    apply script_reaches
    apply statement_reaches
    unfold Build.expression
    apply transfer rfl
    apply assignment_reaches
    apply unary_reaches
    unfold grouped Build.grouping
    apply transfer rfl
    exact cover_reaches inner
  obtain ⟨children,ref,cert,project⟩ := both (bindArgs c (fun _ => false) []) []
  refine ⟨script.parse [],_,?_,found_projects ?_,found_projects (project false none),?_⟩
  · rw [Build.root_parse]
    exact ref
  · rw [Build.root_parse]
    exact raw _ _ _
  · intro valid
    apply cert
    unfold Build.expression
    apply Complete.chain (by intros; constructor; certify_json_local; rfl)
    exact valid

/-- The supplemental parse replaces precisely the parenthesized cover.
The raw and fully refined Script select the same JSON value. -/
theorem wrap_refined {lp rp semi : Token} (left : lp.text.map Fin.val = [40])
    (right : rp.text.map Fin.val = [41]) (last : semi.text.map Fin.val = [59])
    {b : Build c .AssignmentExpression ts} (ok : Reaches choice b (.value tree))
    (complete : ∀ ρ tail, fullyRefined (b.node ρ tail) = true) :
    ∃ (p : Parse c .Script [] (lp :: (ts ++ [rp,semi]))) (new : Node),
      FullyRefines c (root p) new ∧ Script.project choice (root p) = some tree ∧
        Script.project choice new = some tree := by
  obtain ⟨p,n,ref,old,new,_⟩ := wrap_guarded left right last ok complete
  exact ⟨p,n,ref,old,new⟩

/-- Transport the local expression checks through the supplemental parse.
The raw and fully refined Script select the same JSON value. -/
theorem wrap_certified {lp rp semi : Token} (left : lp.text.map Fin.val = [40])
    (right : rp.text.map Fin.val = [41]) (last : semi.text.map Fin.val = [59])
    {b : Build c .AssignmentExpression ts} (ok : Reaches choice b (.value tree))
    (complete : Complete b) :
    ∃ (p : Parse c .Script [] (lp :: (ts ++ [rp,semi]))) (new : Node),
      FullyRefines c (root p) new ∧ Script.project choice (root p) = some tree ∧
        Script.project choice new = some tree ∧ Certificate new := by
  obtain ⟨p,n,ref,old,new,cert⟩ := wrap_guarded left right last ok complete.refined
  exact ⟨p,n,ref,old,new,cert complete⟩

end Ecma262.Grammar.JSONScript.Projection
