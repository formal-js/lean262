module

public import Ecma262.Runtime.ExpressionCoverage.ParameterOperands.Layout
public import Ecma262.Runtime.ExpressionCoverage.Classes.Methods.Static

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode AnnexC StrictMode
open Classes (strict)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {x y n z : Node} {k : NT} {addr path suffix : List Nat}

def Enters (x y : Node) :=
  ∃ path, occurrence x path = some y ∧ ∀ outer pending, atPath outer x path pending = some true

theorem enters_child (mem : y ∈ x.children) (on : entersStrictFunction x y = true) : Enters x y := by
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨[i],by simp [occurrence,slot],?_⟩
  intro outer pending
  simp [atPath,slot,childStrict,on,mode]

theorem Enters.within (h : Enters x y) : Within x y := by
  obtain ⟨_,found,_⟩ := h
  exact ⟨_,found⟩

theorem prepend (found : occurrence n addr = some x)
    (on : ∀ outer pending, atPath outer x path pending = some true) :
    ∀ a b, atPath a n (addr ++ path) b = some true := by
  induction addr generalizing n with
  | nil => cases found; exact on
  | cons i rest ih =>
    cases slot : n.children[i]? <;> simp [occurrence,slot] at found
    intro a b
    simp only [List.cons_append,atPath,slot]
    exact ih found _ _

theorem Enters.trans (loc : Within n x) (h : Enters x y) : Enters n y := by
  obtain ⟨_,found⟩ := loc
  obtain ⟨_,inside,on⟩ := h
  exact ⟨_,occurrence_append found inside,prepend found on⟩

theorem extend (found : occurrence x path = some y) (inside : occurrence y suffix = some z)
    (a b : Bool) (on : atPath a x path b = some true) :
    atPath a x (path ++ suffix) b = some true := by
  induction path generalizing x a b with
  | nil =>
    cases found
    cases suffix with
    | nil => exact on
    | cons i rest =>
      cases slot : y.children[i]? <;> simp [occurrence,slot] at inside
      have modeOn : mode a y = true := Option.some.inj on
      simpa [atPath,modeOn,slot] using AnnexC.inherited inside false
  | cons i rest ih =>
    cases slot : x.children[i]? <;> simp [occurrence,slot] at found
    simp only [atPath,List.cons_append,slot] at on ⊢
    exact ih found _ _ on

structure Supply (ctx : Context) (x : Node) : Prop extends ParameterOperands.Supply ctx x where
  inner : ∀ y, Enters x y → Smaller (Classes.strict ctx) y

theorem innerSupply (s : Supply ctx x) (seen : Enters x y) :
    ParameterOperands.Supply (strict ctx) y :=
  ⟨s.inner _ seen,rfl,fun _ loc => s.agree _ (seen.within.trans loc),
    fun loc => s.grammar (seen.within.trans loc)⟩

theorem input {j : NT} {ts : Grammar.Stream} {ρ : Env} {xs : List Node} (s : Supply ctx x) (valid : Valid ctx x)
    (seen : Enters x (.production j ts ρ xs)) (tag : (Node.production j ts ρ xs).symbol = some k) :
    Input (strict ctx) k (.production j ts ρ xs) := by
  refine ⟨?_,complete_at valid.complete (Classical.choose_spec seen.within),?_⟩
  · cases tag
    exact s.grammar seen.within
  · intro rest z t inside query
    have eq : true = t := Option.some.inj ((AnnexC.inherited inside false).symm.trans query)
    subst t
    obtain ⟨_,found,on⟩ := seen
    exact valid.every _ _ _ (occurrence_append found inside)
      (extend found inside _ _ (on _ _))

end Ecma262.Runtime.ExpressionCoverage.Directive
