module

public import Ecma262.Runtime.ExpressionCoverage.Typed

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar SourceCode ScriptSyntax ExpressionCoverage

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Realm} {opts : Options} {k : NT} {n y z : Node} {s : Site}

theorem Called.retained (p : Called c z) (tag : z.symbol = some nt) : Bindings.Retained c nt z := by
  cases p with
  | @mk k env u suffix ns refined lic step marks =>
    have same : k = nt := by cases step <;> cases tag <;> rfl
    cases same
    exact .make lic step marks

theorem Request.expr_inherit (req : Request r n y s k)
    (kind : k = .ExpressionStatement ∨ k = .ThrowStatement)
    (pos : s.tree.children[i]? = some z) : Inherit n (i::s.path) z := by
  intro outer rest
  rw [List.reverse_cons,List.append_assoc,req.inheritance,List.singleton_append]
  obtain ⟨_,_,_,eq⟩ := req.production
  rw [eq] at pos ⊢
  simp only [StrictMode.atPath,pos]
  rcases kind with rfl|rfl <;> cases outer <;> cases z <;> rfl

def ExprChildren (r : Realm) (opts : Options) (n : Node) (s : Site) :=
  ∀ child ∈ s.tree.children, Input (ExpressionCoverage.script r opts n) .Expression child →
    Typed (ExpressionCoverage.script r opts n) child

theorem Request.expression (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ExpressionStatement ∨ k = .ThrowStatement)
    (ready : ExprChildren r opts n s) : ChildrenReady r opts (config r (base r) n) s.tree.children s.path := by
  intro i z pos tag
  have member := List.mem_of_getElem? pos
  have valid := valid_script ok (path := i::s.path)
    (by rw [List.reverse_cons]; exact occurrence_child req.occurrence pos)
    (req.expr_inherit kind pos)
  apply Typed.expression (ctx := ExpressionCoverage.script r opts n) (ready z member ⟨?_,valid⟩)
  obtain ⟨_,_,_,eq⟩ := req.production
  have layout := req.layout (by rcases kind with rfl|rfl <;> decide) eq
  rw [eq] at member
  apply Called.retained _ tag
  cases z with
  | terminal => contradiction
  | production => exact layout.calls _ member _ _ _ _ rfl
  | token =>
    have origin := req.original
    rw [eq] at origin
    have simple := origin.simple (by rcases kind with rfl|rfl <;> decide)
    change _ ∈ _ at member
    cases simple <;> simp [Node.children] at member

end Ecma262.Runtime.StatementAudit
