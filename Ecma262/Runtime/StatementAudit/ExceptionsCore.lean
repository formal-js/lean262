module

public import Ecma262.Runtime.StatementAudit.Exceptions
public import Ecma262.Runtime.StatementAudit.BindingPatterns
public import Ecma262.Runtime.StatementAudit.BlocksCore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Exceptions
open Grammar ASI ScriptSyntax LoopAudit SourceCode SourceAgreement.Localization Layouts
open Bindings (Retained Row)
open ExpressionCoverage (core)
open AnnexC StrictMode
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {c : Config} {r : Realm} {opts : Options} {src : Source} {n x y : Node} {s : Site}
    {nt k : NT} {ts us a b : Stream} {ρ σ : Env} {xs ys : List Node}
    {path pos : List Nat} {v : Bool}

/-- Test just the shape of the statement arms. All catch parameters,
including nested patterns with initializers and computed keys, are
handled by the binding grammar and expression supply. -/
def simpleTree : Node → Bool := Node.fold fun node below =>
  match node.symbol with
  | some .Block => Blocks.simpleTree node
  | some .BindingPattern => true
  | _ => below.all id

theorem Route.simple (p : Route n pos x path) (test : simpleTree n = true) :
    simpleTree x = true := by
  induction p with
  | self => exact test
  | @child i nt ts ρ xs _ x _ wrap index ih =>
    unfold simpleTree at ih
    rw [Node.fold,Supplemental.fold_children] at ih
    have all : (xs.map simpleTree).all id = true := by
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at wrap
      rcases wrap with rfl|rfl|rfl|rfl <;> exact ih
    exact List.all_eq_true.mp all _ (List.mem_map_of_mem (List.mem_of_getElem? index))

private def safe : Atom → Bool
  | .call k args => k != .ReturnStatement &&
      (args == [.pass .Yield,.pass .Await] || args == [.pass .Yield,.pass .Await,.pass .Return])
  | _ => true

private theorem passes (kind : nt ∈ wrappers) (m : row ∈ rows c nt) (off : ρ .Return = false)
    (member : Tag.call k σ ∈ row.map (symbol c ρ)) :
    σ .Return = false ∧ k ≠ .ReturnStatement := by
  have table : (rows c nt).all (·.all safe) = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨a,ma,h⟩ := List.mem_map.mp member
  have hit := List.all_eq_true.mp (List.all_eq_true.mp table _ m) _ ma
  cases a <;> cases h
  simp only [safe,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at hit
  rcases hit with ⟨no,rfl|rfl⟩
  · exact ⟨rfl,no⟩
  · exact ⟨off,no⟩


private theorem origin_child (origin : Origin c (.production nt ts ρ xs))
    (kind : nt ∈ wrappers) (m : Node.production k us σ ys ∈ xs) :
    Origin c (.production k us σ ys) := by
  have off : ρ .Return = false := by
    obtain ⟨_,_,_,raw,step,eq⟩ := origin
    cases raw with
    | licensed _ _ no => cases step <;> cases eq <;> exact no
  obtain ⟨u,rest,ns,z,marks,lic,step,eq⟩ := origin.invert
  have syn : LexicalAudit.syntactic nt = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨row,mr,fit⟩ := layout syn lic
  have kids : ∃ zs, z = .production nt u ρ zs ∧ RefinesChildren c ns zs := by
    cases step with
    | unchanged => exact ⟨_,rfl,unchanged _⟩
    | production below => exact ⟨_,rfl,below⟩
    | assignment _ _ ctx =>
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with rfl|rfl|rfl|rfl <;> simp [Supplemental.assignmentContext] at ctx
    | _ => simp [wrappers] at kind
  obtain ⟨zs,rfl,below⟩ := kids
  rw [LegacyAudit.production] at eq
  cases eq
  obtain ⟨tags,calls⟩ := preserve_children fit below marks
  obtain ⟨absent,other⟩ := passes (k := k) (σ := σ) kind mr off (by
    rw [←tags]; exact List.mem_map_of_mem m)
  exact (calls _ m _ _ _ _ rfl).origin absent other

/-- Return never becomes enabled en route from script scope to an arm,
including after supplemental refinement and ASI span restoration. -/
theorem Route.origin (p : Route n pos x path) (original : Origin c n)
    (eq : x = .production nt ts ρ xs) : Origin c x := by
  induction p generalizing nt ts ρ xs with
  | self => exact original
  | child _ wrap index ih =>
    rw [eq] at index ⊢
    exact origin_child (ih rfl) wrap (List.mem_of_getElem? index)


theorem arm_form (origin : Origin c (.production .Block ts ρ xs)) :
    Blocks.Form c (Origin c) (.production .Block ts ρ xs) := by
  obtain ⟨_,_,marks,raw,step,eq⟩ := origin
  cases raw with
  | @licensed nt _ _ _ _ licensed _ off =>
    have tag : nt = .Block := by cases step <;> cases eq <;> rfl
    subst nt
    rw [eq]
    exact (Blocks.Form.raw licensed off).restored step marks

open Blocks in
private theorem finishPart {cfg : Config} {ps : List ScriptBody}
    (p : Focus c .StatementListItem y pos false s)
    (leaf : s.tree = .production .BlockStatement ts ρ [.production .Block us σ xs])
    (compiled : compile r opts (.production .Block us σ xs) (0::s.path) cfg false =
      .ok (.block (result (legacy r cfg) ps) (lex ps)))
    (names : Normal (.production .Block us σ xs) ps) (jumps : Closed ps) :
    Part r opts cfg y s := by
  refine ⟨result (legacy r cfg) ps,?_,?_,jumps.flags.1,jumps.flags.2⟩
  · rw [leaf,p.not_tail rfl]
    exact enclose compiled
  · cases p.immediatePath (by decide) leaf
    exact innerNames names

open Blocks in
theorem part (ok : Accepted .script (sourceFeatures r opts) src n) (clean : ExpressionCoverage.Script.Supply r opts n)
    (p : Focus (base r) .StatementListItem y pos false s)
    (origin : Origin (base r) s.tree) (found : occurrence n s.path.reverse = some s.tree)
    (mode : Inherit n s.path s.tree) (test : Blocks.simpleTree s.tree = true) :
    Part r opts (config r (base r) n) y s := by
  obtain ⟨_,_,_,tag,mem,sym⟩ := p.location
  rcases simple_kind test sym mem with rfl|basic
  · obtain ⟨_,_,_,leaf,form⟩ := of_origin origin sym
    cases form with
    | empty =>
      exact finishPart p leaf (Blocks.empty (validAt ok found mode leaf) rfl) Normal.empty (by simp [Closed])
    | @body list _ _ _ _ formed =>
      have inner : Blocks.Each r opts (config r (base r) n) (base r) list (1::0::s.path) := by
        intro z index sub d q
        obtain ⟨listPos,listMode⟩ := innerAt found mode leaf
        exact nestedPart ok (nested_with (y := y) ok clean test) (.first leaf d q) q
          (q.evidence (d.generated formed)) (q.found (d.found listPos))
          (q.inherit_mode (d.inherit_mode listMode))
      obtain ⟨_,ord⟩ := order formed (1::0::s.path) false
      obtain ⟨_,done,names,closed⟩ := assemble ord inner
      exact finishPart p leaf (body (validAt ok found mode leaf) rfl (names.enclose ord) done)
        (names.enclose ord) closed
  · exact ordinaryPart ok clean p origin found mode sym basic

theorem arm (ok : Accepted .script (sourceFeatures r opts) src n) (clean : ExpressionCoverage.Script.Supply r opts n)
    (origin : Origin (base r) (.production .Block ts ρ xs))
    (found : occurrence n path.reverse = some (.production .Block ts ρ xs))
    (mode : Inherit n path (.production .Block ts ρ xs))
    (test : Blocks.simpleTree (.production .Block ts ρ xs) = true) :
    Block r opts (config r (base r) n) (.production .Block ts ρ xs) path := by
  cases arm_form origin with
  | empty => exact empty rfl
  | @body list _ _ _ _ formed =>
    have listPos : occurrence n (1::path).reverse = some list := by
      rw [List.reverse_cons]
      exact occurrence_child found rfl
    have listMode : Inherit n (1::path) list := by
      intro outer rest
      rw [List.reverse_cons,List.append_assoc,mode]
      cases outer <;> cases list <;> rfl
    have inner : Blocks.Each r opts (config r (base r) n) (base r) list (1::path) := by
      intro z index sub d q
      exact part ok clean q (q.evidence (d.generated formed))
        (q.found (d.found listPos)) (q.inherit_mode (d.inherit_mode listMode))
        (Blocks.checkedItem test d q)
    obtain ⟨_,ord⟩ := order formed (1::path) false
    obtain ⟨_,done,names,closed⟩ := Blocks.assemble ord inner
    exact block_of_list ok found mode done (names.enclose ord) closed

theorem ready_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (_kind : k = .TryStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : simpleTree s.tree = true) : Ready r opts n y s k := by
  intro x path route found mode nt tag p
  have checked := route.simple test
  unfold Demand
  rw [tag]
  split
  · rename_i eq
    cases eq
    have input : ExpressionCoverage.Input (ExpressionCoverage.script r opts n) .BindingPattern x :=
      ⟨p,ExpressionCoverage.valid_script ok found mode⟩
    have loc : ExpressionCoverage.Within n x := ⟨_,found⟩
    refine BindingPatterns.patternWithin input loc
      ⟨Bool.or_false _,BindingPatterns.aligned ok.parsed (.self _),?_⟩ path
    exact fun _ below => clean.typed below.position (by decide) (by decide)
  · rename_i eq
    cases eq
    obtain ⟨ts,ρ,xs,rfl⟩ : ∃ ts ρ xs, x = .production .Block ts ρ xs := by
      cases p with
      | make _ step => cases step <;> exact ⟨_,_,_,rfl⟩
    exact arm ok clean (route.origin req.original rfl) found mode checked
  · trivial

theorem install_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .TryStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : simpleTree s.tree = true) :
    Installed r opts (config r (base r) n) s.tree s.path :=
  install ok req kind (ready_with ok req kind clean test)

theorem local_with (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .TryStatement) (clean : ExpressionCoverage.Script.Supply r opts n)
    (test : simpleTree s.tree = true) : Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_with ok req kind clean test)

theorem ready_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (_kind : k = .TryStatement) (clean : core n = true)
    (test : simpleTree s.tree = true) : Ready r opts n y s k := by
  exact ready_with ok req _kind (.of_core clean) test

theorem install_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .TryStatement) (clean : core n = true)
    (test : simpleTree s.tree = true) :
    Installed r opts (config r (base r) n) s.tree s.path :=
  install ok req kind (ready_core ok req kind clean test)

theorem local_core (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .TryStatement) (clean : core n = true)
    (test : simpleTree s.tree = true) : Local r opts (config r (base r) n) y s :=
  local_of_ready ok req kind (ready_core ok req kind clean test)

end Ecma262.Runtime.StatementAudit.Exceptions
