module

public import Ecma262.Runtime.ModuleCoverage.Operands
public import Ecma262.Runtime.ModuleCoverage.Simple.Grammar

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Simple
open Grammar SourceCode AnnexC ScriptSyntax ExportAudit
open ExpressionCoverage (core core_down occurrence_append)
open StatementAudit (Chain Origin Focus Action plain simpleKinds)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {r : Realm} {opts : Options} {src : Source} {n x : Node} {c : Config}
    {a : Article} {articles : List Article} {i : Nat} {path : List Nat}
    {k : NT} {ts us vs : Grammar.Stream} {ρ σ τ : Env} {xs : List Node}

/-- A tree-only classification. Core covers the expression of either
an ExpressionStatement or a ThrowStatement, including nested calls. -/
def supported : Node → Bool
  | .production .StatementListItem _ _ [.production .Statement _ _
      [s@(.production k ..)]] => simpleKinds.contains k && core s
  | _ => false

theorem action_from (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some (.production k ts ρ xs))
    (form : StatementAudit.Simple k xs) (supply : Operands.Supply r opts (.production k ts ρ xs))
    (base : List Nat) : ∃ act, Action r opts (ModuleBody.cfg r) base k xs act := by
  cases form with
  | empty => exact ⟨_,.empty⟩
  | debugger => exact ⟨_,.debugger⟩
  | @expression span env ys endTokens =>
    let e := Node.production .Expression span env ys
    have found : occurrence n (path ++ [0]) = some e := occurrence_append pos rfl
    have typed := (supply e ⟨[0],rfl⟩).get (by decide) (Expressions.input ok found)
    obtain ⟨_,code,_⟩ := typed (0::base) false
    exact ⟨_,.expr code⟩
  | @thrown kw span env ys endTokens =>
    let e := Node.production .Expression span env ys
    have found : occurrence n (path ++ [1]) = some e := occurrence_append pos rfl
    have typed := (supply e ⟨[1],rfl⟩).get (by decide) (Expressions.input ok found)
    obtain ⟨_,code,_⟩ := typed (1::base) false
    exact ⟨_,.thrown code⟩

theorem action_with (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some (.production k ts ρ xs))
    (form : StatementAudit.Simple k xs) (supply : Operands.Supply r opts n)
    (base : List Nat) : ∃ act, Action r opts (ModuleBody.cfg r) base k xs act :=
  action_from ok pos form (fun y sub => supply y (ExpressionCoverage.Within.trans ⟨_,pos⟩ sub)) base

def wrap (vs : Grammar.Stream) (τ : Env) (us : Grammar.Stream) (σ : Env) (x : Node) :=
  Node.production .StatementListItem vs τ [.production .Statement us σ [x]]

/-- The syntax address and the reversed compiler path go through
both wrapper productions. Module statements have no tail position. -/
theorem compiled (ok : Accepted .module (sourceFeatures r opts) src n)
    (pos : occurrence n path = some (wrap vs τ us σ (.production k ts ρ xs)))
    (source : Chain c (Origin c) .StatementListItem (wrap vs τ us σ (.production k ts ρ xs)))
    (kind : k ∈ simpleKinds) (supply : Operands.Supply r opts (.production k ts ρ xs)) (i : Nat) :
    ∃ act, Action r opts (ModuleBody.cfg r) [0,0,i] k xs act ∧
      translateBody r (ModuleBody.cfg r) opts (wrap vs τ us σ (.production k ts ρ xs)) [i] =
        .ok (.body (plain act)) := by
  have ready : runtimeCoversReady (wrap vs τ us σ (.production k ts ρ xs)) = true := by
    have complete := (Expressions.valid ok pos).complete
    rw [runtimeCoversReady_eq]
    rwa [Supplemental.normalize_complete complete]
  have leaf : occurrence n (path ++ [0,0]) = some (.production k ts ρ xs) :=
    occurrence_append pos rfl
  unfold wrap at source
  cases source with
  | base => contradiction
  | wrap outer edge statement =>
    cases statement with
    | base => contradiction
    | wrap inner next form =>
      cases form with
      | wrap impossible =>
        simp only [simpleKinds,List.mem_cons,List.not_mem_nil,or_false] at kind
        rcases kind with rfl|rfl|rfl|rfl <;> contradiction
      | base member origin =>
        obtain ⟨effect,act⟩ := action_from ok leaf (origin.simple kind) supply [0,0,i]
        have focus : Focus c .StatementListItem (wrap vs τ us σ (.production k ts ρ xs))
            [i] false ⟨.production k ts ρ xs,[0,0,i],false⟩ :=
          .next outer edge (.next inner next (.leaf member))
        refine ⟨effect,act,?_⟩
        unfold translateBody
        rw [ready]
        exact (focus.compile_eq r opts (ModuleBody.cfg r)).trans act.compiled

end Ecma262.Runtime.ModuleCoverage.Simple
