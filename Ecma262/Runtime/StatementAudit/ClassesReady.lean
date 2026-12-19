module

public import Ecma262.Runtime.StatementAudit.ClassesGrammar
public import Ecma262.Runtime.ClassAudit.Source

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Classes
open Grammar ScriptSyntax SourceCode AnnexC StrictMode
open LoopAudit (compile)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {src : Source} {n x y : Node}
    {s : Site} {nt k : NT} {ts us vs a : Stream} {ρ σ τ : Env} {xs ys : List Node}
    {path : List Nat}

def strict (r : Realm) (n : Node) := {config r (base r) n with strict := true}

/-- The only leaves demanded of other translations are the heritage
expression and the elements immediately in this class. This traversal
does not enter a method, field, static block, or an inner class. -/
inductive Route (root : Node) (start : List Nat) : Node → List Nat → Prop
  | self : Route root start root start
  | child {nt : NT} {ts : Stream} {ρ : Env} {xs : List Node} {path : List Nat} {x : Node}
      (above : Route root start (.production nt ts ρ xs) path)
      (wrapper : nt ∈ NT.ClassDeclaration :: levels)
      (index : xs[i]? = some x) : Route root start x (i::path)

def Demand (r : Realm) (opts : Options) (n x : Node) (path : List Nat) : Prop :=
  match x.symbol with
  | some .ClassHeritage =>
    ∀ expr, x.children[1]? = some expr → expr.symbol = some .LeftHandSideExpression →
      ∃ e, compile r opts expr (1::path) (strict r n) false = .ok (.expr e)
  | some .ClassElement =>
    ∃ m, compile r opts x path (strict r n) false = .ok (.elements [⟨x,m⟩])
  | _ => True

def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (_k : NT) : Prop :=
  ∀ x path, Route s.tree s.path x path → Demand r opts n x path

def Below (r : Realm) (opts : Options) (n root : Node) (start : List Nat) :=
  ∀ x path, Route root start x path → Demand r opts n x path

theorem Route.extend (a : Route n pos x path) (b : Route x path y loc) : Route n pos y loc := by
  induction b with
  | self => exact a
  | child _ wrapper index ih => exact .child ih wrapper index

theorem Below.child (h : Below r opts n (.production nt ts ρ xs) path)
    (kind : nt ∈ NT.ClassDeclaration :: levels) (index : xs[i]? = some x) :
    Below r opts n x (i::path) := by
  intro y loc mark
  exact h _ _ (Route.extend (.child .self kind index) mark)

theorem Below.current (h : Below r opts n x path) : Demand r opts n x path := h _ _ .self

theorem Route.promote (p : Route n startPath x path) (hit : x.contains nt = true) :
    n.contains nt = true := by
  induction p with
  | self => exact hit
  | child _ _ index ih =>
    apply ih
    rw [Node.contains,Node.fold,Supplemental.fold_children]
    apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem (List.mem_of_getElem? index),hit⟩)

theorem Route.contains (p : Route n startPath x path) (tag : x.symbol = some nt) :
    n.contains nt = true := by
  apply p.promote
  cases x <;> rw [Node.contains,Node.fold] <;> simp only [tag,beq_self_eq_true,Bool.true_or]

theorem ready_plain (noBase : s.tree.contains .ClassHeritage = false)
    (noElements : s.tree.contains .ClassElement = false) : Ready r opts n y s k := by
  intro x path route
  unfold Demand
  split
  · rename_i tag
    exact False.elim (Bool.false_ne_true (noBase.symm.trans (route.contains tag)))
  · rename_i tag
    exact False.elim (Bool.false_ne_true (noElements.symm.trans (route.contains tag)))
  · exact True.intro

theorem name_checked (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (leaf : s.tree = .production .ClassDeclaration ts ρ [.terminal a,
      .production .BindingIdentifier us σ xs,.production .ClassTail vs τ ys]) :
    ∃ name, boundNames s.tree = .ok [name] ∧
      compile r opts (.production .BindingIdentifier us σ xs) (1::s.path) (strict r n) false =
        .ok (.name name) := by
  have occ := req.occurrence
  rw [leaf] at occ
  have found := occurrence_child (i := 1) occ rfl
  have mode : atPath (scriptIsStrict n) n (s.path.reverse ++ [1]) = some true := by
    rw [req.inheritance,leaf]
    cases scriptIsStrict n <;> rfl
  have checked := (local_checked ok found mode).1
  have valid : validIdentifier true false (.production .BindingIdentifier us σ xs) = true := by
    change (if validIdentifier true false (.production .BindingIdentifier us σ xs) then
      (.ok () : ModuleResult Unit) else .error .syntaxError) = _ at checked
    split at checked
    · assumption
    · contradiction
  obtain ⟨names,pass⟩ := bound ok req
  have id : boundNames (.production .BindingIdentifier us σ xs) = .ok names := by
    rw [leaf] at pass; exact pass
  obtain ⟨name,rfl,decoded⟩ := Hoistable.id_same ok.parsed found rfl id
  exact ⟨name,pass,DeclarationAudit.compile_id valid valid decoded⟩

theorem tail_checked (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s .ClassDeclaration)
    (leaf : s.tree = .production .ClassDeclaration ts ρ [.terminal a,
      .production .BindingIdentifier us σ xs,.production .ClassTail vs τ ys]) :
    validClassTail (.production .ClassTail vs τ ys) = true := by
  have occ := req.occurrence
  rw [leaf] at occ
  have found := occurrence_child (i := 2) occ rfl
  have mode : atPath (scriptIsStrict n) n (s.path.reverse ++ [2]) = some true := by
    rw [req.inheritance,leaf]
    cases scriptIsStrict n <;> rfl
  have passed := ok.errors
  unfold check checkMode at passed
  have checked := ((sequence_ok _ _).mp passed).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have guard := checked_at checked.2.2 found mode
  change (if validClassTail (.production .ClassTail vs τ ys) then (.ok () : ModuleResult Unit)
    else .error .syntaxError) = _ at guard
  split at guard
  · assumption
  · contradiction

end Ecma262.Runtime.StatementAudit.Classes
