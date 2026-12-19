module

public import Ecma262.Runtime.StatementAudit.SiteInfo

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax

variable {r : Realm} {opts : Options} {c : Config} {nt k : NT}
    {ts : Grammar.Stream} {ρ : Env} {xs : List Node} {s : Site} {path pos : List Nat}
    {x y n : Node} {test : NT → Node → Bool}

/-- Inspect only direct items. Descending through a statement or
declaration is the responsibility of its own test, so that, for
example, a loop can admit jumps which are illegal at the top level. -/
def inspect (test : NT → Node → Bool) : Node → Bool := Node.fold fun node below =>
  match node.symbol with
  | some nt => if leaves.contains nt then test nt node else below.all id
  | none => true

theorem inspect_child (h : inspect test (.production nt ts ρ xs) = true)
    (other : nt ∉ leaves) (mem : x ∈ xs) : inspect test x = true := by
  unfold inspect at h
  rw [Node.fold,Supplemental.fold_children] at h
  change (if leaves.contains nt then test nt (.production nt ts ρ xs)
    else (xs.map (inspect test)).all id) = true at h
  rw [ite_eq_right (fun yes => other (List.contains_iff_mem.mp yes))] at h
  exact List.all_eq_true.mp h _ (List.mem_map_of_mem mem)

theorem Direct.inspect_item (d : Direct x path y pos) (h : inspect test x = true) :
    inspect test y = true := by
  induction d with
  | first => exact inspect_child h (by decide) (.head _)
  | prior _ ih => exact ih (inspect_child h (by decide) (.head _))
  | last => exact inspect_child h (by decide) (.tail _ (.head _))

theorem Focus.inspect_item (f : Focus c nt y pos tail s)
    (h : inspect test y = true) (tag : s.tree.symbol = some k) :
    test k s.tree = true := by
  induction f with
  | leaf m =>
    cases Option.some.inj tag
    unfold inspect at h
    rw [Node.fold] at h
    simpa only [Node.symbol,List.contains_iff_mem,ite_eq_left m] using h
  | next m _ _ ih =>
    have disjoint : ∀ t ∈ wrappers, t ∉ leaves := by decide
    exact ih (inspect_child h (disjoint _ m) (.head _)) tag

theorem Request.inspect_item (req : Request r n y s k) (h : inspect test n = true) :
    test k s.tree = true := by
  obtain ⟨_,_,_,_,_,_,rfl,d,f⟩ := req.direct
  exact f.inspect_item (d.inspect_item (inspect_child (inspect_child h (by decide) (.head _))
    (by decide) (.head _))) req.tag

end Ecma262.Runtime.StatementAudit
