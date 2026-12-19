module

public import Ecma262.Runtime.StatementAudit.ClassesCompiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ScriptSyntax SourceCode SourceAgreement.Localization Layouts
open LoopAudit (compile pieces)
open DeclarationAudit (childrenAt children_cons children_nil terminal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node}
    {s : Site} {nt k : NT} {ts us : Stream} {ρ σ : Env} {xs : List Node}
    {path : List Nat}

/-- Each nonterminal on an actual class route has a derivation with its
true suffix, and the refinement and ASI mask local to that occurrence. -/
theorem Route.called (route : Route x startPath y path) (origin : Origin (base r) x)
    (production : y = .production nt ts ρ xs) : Called (base r) y := by
  induction route generalizing nt ts ρ xs with
  | self =>
    subst x
    obtain ⟨_,_,_,_,_,licensed,step,eq⟩ := origin.invert
    rw [eq]
    exact .mk licensed step _
  | @child i level span env children pos child above wrapper index ih =>
    have parent := ih rfl
    have info : Layout (base r) level env children := by
      apply called_layout parent
      rcases List.mem_cons.mp wrapper with rfl|nested
      · exact .head _
      · exact .tail _ (.tail _ nested)
    exact info.calls _ (List.mem_of_getElem? index) _ _ _ _ production

def elementKinds : List NT := [.MethodDefinition,.FieldDefinition,.ClassStaticBlock]

def Members (r : Realm) (opts : Options) (n x : Node) (path : List Nat) :=
  ∀ i child, x.children[i]? = some child → ∀ nt ∈ elementKinds, child.symbol = some nt →
    ∃ m, compile r opts child (i::path) (strict r n) false = .ok (.member m)

def ChildrenReady (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) :=
  ∀ x path, Route s.tree s.path x path →
    match x.symbol with
    | some .ClassElement => Members r opts n x path
    | some .ClassHeritage => Demand r opts n x path
    | _ => True

private theorem elementCompile (parts : childrenAt r opts (strict r n) path 0 xs = .ok ps) :
    compile r opts (.production .ClassElement ts ρ xs) path (strict r n) false =
      classPiece r (strict r n) (.production .ClassElement ts ρ xs) path .ClassElement ps := by
  apply ClassAudit.compile_at .ClassElement (by decide) (by decide) trivial (cfg := strict r n)
  simp only [pieces,Bool.false_and,Bool.and_false,show (NT.ClassElement == .IfStatement) = false from rfl,
    Bool.false_eq_true,ite_false]
  exact parts

private theorem singleton_word {c : Config} (m : row ∈ rows c .ClassElement)
    (fit : Fits c ρ row xs) (step : RefinesChildren c xs ys)
    (eq : [.terminal w] = LegacyAudit.restored marks ys) : spelling w = [59] := by
  have h : row = [.word (spelling w)] := by
    clear m
    cases step with
    | nil => contradiction
    | cons head more =>
      cases more with
      | cons => simp [LegacyAudit.restored] at eq
      | nil =>
        cases fit with
        | call => cases head <;> cases eq
        | token => cases head <;> cases eq
        | word _ tail =>
          cases head
          cases eq
          cases tail
          simp [spelling]
  rw [h] at m
  change _ ∈ [_,_,_,_,_,_] at m
  simpa using m

private theorem semicolon {c : Config}
    (decl : Called c (.production .ClassElement ts ρ [.terminal w])) : spelling w = [59] := by
  generalize names : [Node.terminal w] = elems at decl
  generalize eq : Node.production .ClassElement ts ρ elems = n at decl
  cases decl with
  | @mk k σ u rest ns z p step marks =>
    have tags : NT.ClassElement = k ∧ ρ = σ := by cases step <;> cases eq <;> exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := tags
    obtain ⟨row,m,fit⟩ := Layouts.layout rfl p
    have kids : ∃ ys, z = .production .ClassElement u ρ ys ∧ RefinesChildren c ns ys := by
      cases step with
      | unchanged => exact ⟨_,rfl,unchanged _⟩
      | production below => exact ⟨_,rfl,below⟩
      | assignment _ _ ctx => simp [Supplemental.assignmentContext] at ctx
    obtain ⟨_,rfl,below⟩ := kids
    rw [LegacyAudit.production] at eq
    exact singleton_word m fit below (names.trans (Node.production.inj eq).2.2.2)

theorem compile_element (decl : Called (base r) (.production .ClassElement ts ρ xs))
    (members : Members r opts n (.production .ClassElement ts ρ xs) path) :
    ∃ m, compile r opts (.production .ClassElement ts ρ xs) path (strict r n) false =
      .ok (.elements [⟨.production .ClassElement ts ρ xs,m⟩]) := by
  obtain ⟨row,mem,shape⟩ := projection (called_layout decl (by decide))
  change row ∈ [_,_,_,_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · cases shape with | call _ z =>
    cases z
    obtain ⟨m,child⟩ := members 0 _ rfl .MethodDefinition (by decide) rfl
    refine ⟨m,?_⟩
    rw [elementCompile (n := n) (r := r) (children_cons child children_nil)]
    rfl
  · cases shape with | word rest =>
    cases rest with | call _ z =>
    cases z
    obtain ⟨m,child⟩ := members 1 _ rfl .MethodDefinition (by decide) rfl
    refine ⟨m,?_⟩
    rw [elementCompile (n := n) (r := r) (children_cons terminal (children_cons child children_nil))]
    rfl
  · cases shape with | call _ rest =>
    cases rest with | word z =>
    cases z
    obtain ⟨m,child⟩ := members 0 _ rfl .FieldDefinition (by decide) rfl
    refine ⟨m,?_⟩
    rw [elementCompile (n := n) (r := r) (children_cons child (children_cons terminal children_nil))]
    rfl
  · cases shape with | word more =>
    cases more with | call _ rest =>
    cases rest with | word z =>
    cases z
    obtain ⟨m,child⟩ := members 1 _ rfl .FieldDefinition (by decide) rfl
    refine ⟨m,?_⟩
    rw [elementCompile (n := n) (r := r) (children_cons terminal
      (children_cons child (children_cons terminal children_nil)))]
    rfl
  · cases shape with | call _ z =>
    cases z
    obtain ⟨m,child⟩ := members 0 _ rfl .ClassStaticBlock (by decide) rfl
    refine ⟨m,?_⟩
    rw [elementCompile (n := n) (r := r) (children_cons child children_nil)]
    rfl
  · cases shape with | word z =>
    cases z
    refine ⟨.empty,?_⟩
    rw [elementCompile (n := n) (r := r) (children_cons terminal children_nil),semicolon decl]
    rfl


private theorem noToken {c : Config} {t : Token} {i : Nat}
    (kind : nt ∈ NT.ClassDeclaration :: levels) (info : Layout c nt ρ xs)
    (hit : xs[i]? = some (.token k t ns)) : False := by
  obtain ⟨row,m,tags⟩ := info.row
  have found := List.mem_map_of_mem (f := tag) (List.mem_of_getElem? hit)
  rw [tags] at found
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl
  · change row ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [symbol,tag] at found
  · change row ∈ [_,_,_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp [symbol,tag] at found
  · change row ∈ [_] at m
    cases List.mem_singleton.mp m
    simp [symbol,tag] at found
  · change row ∈ [_] at m
    cases List.mem_singleton.mp m
    simp [symbol,tag] at found
  · change row ∈ [_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [symbol,tag] at found

theorem Route.not_token (route : Route s.tree s.path x path)
    (req : Request r n y s .ClassDeclaration) (eq : x = .token nt t ns) : False := by
  cases route with
  | self =>
    obtain ⟨_,_,_,leaf⟩ := req.production
    rw [leaf] at eq
    contradiction
  | @child i level span env children pos child above wrapper index =>
    have parent := above.called req.original rfl
    have info : Layout (base r) level env children := by
      apply called_layout parent
      rcases List.mem_cons.mp wrapper with rfl|nested
      · exact .head _
      · exact .tail _ (.tail _ nested)
    rw [eq] at index
    exact noToken wrapper info index

theorem ready_of_children (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (children : ChildrenReady r opts n y s k) : Ready r opts n y s k := by
  subst k
  intro x path route
  have ready := children x path route
  cases x with
  | terminal => exact True.intro
  | token => exact False.elim (route.not_token req rfl)
  | production nt span env ns =>
    by_cases elem : nt = .ClassElement
    · subst nt
      exact compile_element (route.called req.original rfl) ready
    by_cases hereditary : nt = .ClassHeritage
    · subst nt; exact ready
    unfold Demand
    split <;> simp_all only [Node.symbol,Option.some.injEq] <;> trivial

private theorem child_hit {i : Nat} (slot : x.children[i]? = some y) (tag : y.symbol = some nt) :
    x.contains nt = true := by
  have inside : y.contains nt = true := by
    cases y <;> rw [Node.contains,Node.fold] <;> simp only [tag,beq_self_eq_true,Bool.true_or]
  cases x with
  | terminal => contradiction
  | token | production =>
    rw [Node.contains,Node.fold,Supplemental.fold_children]
    apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? slot),inside⟩)

/-- Empty ClassElements are handled by the grammar and compiler proofs
alone. A semicolon is a ClassElement, not an empty method or a field. -/
theorem ready_simple (req : Request r n y s k) (kind : k = .ClassDeclaration)
    (noBase : s.tree.contains .ClassHeritage = false)
    (noMethods : s.tree.contains .MethodDefinition = false)
    (noFields : s.tree.contains .FieldDefinition = false)
    (noBlocks : s.tree.contains .ClassStaticBlock = false) : Ready r opts n y s k := by
  apply ready_of_children req kind
  intro x path route
  split
  · intro i node slot nt member tag
    have hit := route.promote (child_hit slot tag)
    simp only [elementKinds,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · rw [noMethods] at hit; contradiction
    · rw [noFields] at hit; contradiction
    · rw [noBlocks] at hit; contradiction
  · rename_i tag
    exact False.elim (Bool.false_ne_true (noBase.symm.trans (route.contains tag)))
  · exact True.intro

end Ecma262.Runtime.StatementAudit.Classes
