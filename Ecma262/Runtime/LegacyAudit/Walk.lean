module

public import Ecma262.Runtime.LegacyAudit.Local
public import Ecma262.Runtime.LegacyAudit.Refinement

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.LegacyAudit
open Grammar Grammar.LegacyFunctions StatementErrors

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {xs : List Node} {nt : NT} {ts : Grammar.Stream} {ρ : Env} {legacy : Bool}

def Enters (s : Scope) (n : Node) := s.current.isSome = true → Safe n

def Succeeds (legacy : Bool) (n : Node) : Prop :=
  ∀ path s, Enters s n → Pass (n.fold (walk legacy) path s)

private def visit (legacy : Bool) (xs : List Node) (path : List Nat) (s : Scope) :
    ModuleResult (List Site) := do
  let seq ← (xs.map (Node.fold (walk legacy))).zipIdx.mapM
    fun (step,i) => step (i::path) s
  return seq.flatten

private theorem indexed {x : α} {xs : List α} (mem : (x,i) ∈ xs.zipIdx) : x ∈ xs := by
  obtain ⟨_,_,eq⟩ := List.mem_zipIdx mem
  rw [eq]
  exact List.getElem_mem ..

private theorem descend (sub : ∀ x ∈ xs, Succeeds legacy x)
    (guard : ∀ x ∈ xs, Enters s x) : Pass (visit legacy xs path s) := by
  unfold visit
  apply pass_bind.mpr
  have all : Pass ((xs.map (Node.fold (walk legacy))).zipIdx.mapM
      fun (step,i) => step (i::path) s) := by
    apply pass_map.mpr
    rintro ⟨step,i⟩ m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp (indexed m)
    exact sub x h _ _ (guard x h)
  obtain ⟨vals,h⟩ := all
  exact ⟨vals,h,_,rfl⟩

private theorem paired {f : Node → α} (m : (x,a) ∈ xs.zip (xs.map f)) :
    x ∈ xs ∧ a = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩|m
    · exact ⟨.head _,rfl⟩
    exact ⟨.tail _ (ih m).1,(ih m).2⟩

private theorem flatten {p : ModuleResult (List (List Site))} (h : Pass p) :
    Pass (do let lists ← p; return lists.flatten : ModuleResult (List Site)) := by
  obtain ⟨_,hp⟩ := h
  rw [hp]; exact ⟨_,rfl⟩

private theorem synthetic (ok : Verified (.production .IfStatement ts ρ xs))
    (shape : fits .IfStatement (xs.map Node.symbol) = true)
    (sub : ∀ x ∈ xs, Succeeds legacy x) (path : List Nat) (s : Scope) :
    Pass (walk legacy (.production .IfStatement ts ρ xs)
      (xs.map (Node.fold (walk legacy))) path s) := by
  have arms := (syntheticBlocks_names _).mp (ok.arms rfl)
  rw [walk]
  dsimp only [Node.children]
  apply flatten
  apply pass_map.mpr
  rintro ⟨⟨child,step⟩,i⟩ mem
  obtain ⟨m,rfl⟩ := paired (indexed mem)
  dsimp only
  split
  · rename_i yes
    obtain ⟨id,hn⟩ := arms child m (eq_of_beq yes)
    simp only [test,hn]
    exact ⟨_,rfl⟩
  exact sub _ m _ _ (fun _ => crossing_safe (by decide) shape _ m)

private theorem continuing (sub : ∀ x ∈ xs, Succeeds legacy x)
    (shape : fits nt (xs.map Node.symbol) = true)
    (enter : Enters s (.production nt ts ρ xs)) (path : List Nat)
    (m : nt ∈ outer ∨ nt ∈ crossing ∨ nt ∈ [.StatementList,.CaseClauses,.CaseClause,.DefaultClause]) :
    Pass (visit legacy xs path s) := by
  apply descend sub
  intro child mem some
  have guard := enter some
  rcases m with top|cross|carry
  · have excluded := guard.1
    simp [Node.symbol,top] at excluded
  · exact crossing_safe cross shape child mem
  · have legal := guard.2 (by
      simp only [carriers,Node.symbol,Option.any,List.contains_iff_mem]
      simp at carry
      rcases carry with rfl|rfl|rfl|rfl <;> decide)
    apply transfer _ shape legal child mem
    simp at carry
    rcases carry with rfl|rfl|rfl|rfl <;> decide

private theorem go (node : Node) (ok : Verified node)
    (sub : ∀ x ∈ node.children, Succeeds legacy x) (well : Form node)
    (enter : Enters s node) (path : List Nat) :
    Pass (walk legacy node (node.children.map (Node.fold (walk legacy))) path s) := by
  cases well with
  | terminal | token => exact ⟨_,rfl⟩
  | @prod nt xs ts ρ shape _ =>
    simp only [Node.children] at sub ⊢
    conv => arg 1; delta walk; whnf
    split
    case h_1 =>
      rename_i eq
      cases eq
      split
      · exact ⟨_,rfl⟩
      · rename_i use
        have names := (enter (by cases eq : s.current <;> simp [eq] at use ⊢)).2 rfl
        obtain ⟨id,bound⟩ := item names
        simp only [test,bound]
        exact ⟨_,rfl⟩
    case h_2 | h_3 =>
      rename_i eq
      cases eq
      obtain ⟨names,h⟩ := ok.block (by simp [Node.symbol])
      rw [h]
      exact descend sub (s := ⟨s.allNames,some names⟩) (path := path)
        (fun _ m _ => transfer (by decide) shape ⟨_,h⟩ _ m)
    case h_4 =>
      rename_i eq
      cases eq
      exact synthetic ok shape sub path s
    case h_5 | h_6 | h_7 =>
      rename_i eq
      cases eq
      obtain ⟨names,h⟩ := ok.restricted (by simp) shape legacy
      rw [h]
      exact descend sub (s := {s with outer := s.outer ++ names}) (path := path)
        (fun _ m _ => crossing_safe (by decide) shape _ m)
    case h_8 =>
      rename_i eq
      cases eq
      have next := continuing sub shape enter path
      split <;> first | exact next (by decide) | exact ⟨_,rfl⟩
    case h_9 => exact ⟨_,rfl⟩

theorem succeeds (well : Form node) (verified : Every node) (legacy : Bool) :
    Succeeds legacy node := by
  induction node using Supplemental.childrenInduction with
  | step n ih =>
    intro path s enter
    have step : n.fold (walk legacy) = walk legacy n (n.children.map (Node.fold (walk legacy))) := by
      cases n <;> simp only [Node.fold,Node.children,Supplemental.fold_children,List.map_nil]
    rw [step]
    cases n with
    | terminal | token => exact ⟨_,rfl⟩
    | production =>
      apply go _ verified.root _ well enter
      intro x h
      cases well with
      | prod shape each => exact ih x h (each _ h) (verified.child h)

end Ecma262.Runtime.LegacyAudit
