module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Try

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List ScriptBody} {b : ScriptBody}

/-- Stop at the first statement list of each clause. In particular a
function expression inside the discriminant or case selector contributes
no statement list to the surrounding switch. -/
def bodies : Node → List Node
  | x@(.production k _ _ ys) =>
    if k = .StatementList then [x]
    else if k = .Expression then []
    else ys.attach.flatMap (fun y => bodies y.val)
  | _ => []
termination_by x => sizeOf x
decreasing_by
  have h := List.sizeOf_lt_of_mem y.property
  simp
  omega

theorem member {x y : Node} (h : y ∈ bodies x) :
    y.symbol = some .StatementList ∧ Within x y ∧ sizeOf y ≤ sizeOf x := by
  rw [bodies.eq_def] at h
  split at h
  · rename_i k ts ρ ys
    split at h
    · subst k
      obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl,⟨[],rfl⟩,Nat.le_refl _⟩
    split at h
    · contradiction
    obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨kind,inside,le⟩ := member mem
    have start : Within (.production k ts ρ ys) (.production k ts ρ ys) := ⟨[],rfl⟩
    refine ⟨kind,(start.child p.property).position.trans inside,?_⟩
    have small := List.sizeOf_lt_of_mem p.property
    simp
    omega
  · contradiction
termination_by sizeOf x
decreasing_by
  subst_vars
  have small := List.sizeOf_lt_of_mem p.property
  simp
  omega

def Prepared (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ y ∈ bodies x, Items r opts (underSwitch m) y

theorem Prepared.child (h : Prepared r opts m (.production k ts ρ ys))
    (other : k ≠ .StatementList ∧ k ≠ .Expression) (mem : y ∈ ys) :
    Prepared r opts m y := by
  intro z found
  apply h
  rw [bodies.eq_def]
  simp only [ite_eq_right other.1,ite_eq_right other.2]
  exact List.mem_flatMap.mpr ⟨⟨y,mem⟩,List.mem_attach ..,found⟩

theorem Prepared.list (h : Prepared r opts m (.production .StatementList ts ρ ys)) :
    Items r opts (underSwitch m) (.production .StatementList ts ρ ys) := by
  apply h
  rw [bodies.eq_def]
  exact List.mem_singleton_self _

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
