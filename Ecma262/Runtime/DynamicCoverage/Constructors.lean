module

public import Ecma262.Runtime.DynamicCoverage.Pieces
public import Ecma262.Runtime.DynamicCoverage.Generators

@[expose] public section

namespace Ecma262.Runtime.DynamicCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
variable {kind : DynamicKind} {texts : List JSString} {text : JSString}
  {source : DynamicSource kind texts text} {p b e : Node}
open DynamicAudit

/-- All three compiler calls succeed on their own independently
parsed trees. The complete expression may have an internal name,
whereas the closure uses the separately parsed parameters and body. -/
theorem translated (ok : DynamicAccepted (sourceFeatures r opts) source p b e) :
    Translated r kind p b e opts := by
  obtain ⟨_,param⟩ := parameterPiece ok
  obtain ⟨labels,_,code,_⟩ := bodyPiece ok
  obtain ⟨_,full⟩ := expressionPiece ok
  refine ⟨?_,?_,?_,fun _ => labels⟩
  · rw [param]; rfl
  · rw [code]; rfl
  · rw [full]; rfl

variable {δ : Dispatch} {h h' : Heap} {ctor fn : ObjectId} {nt : Option ObjectId}

/-- A complete characterization of successful calls to all four
constructors, including the zero-argument case. The host can affect
the heap before any of the three parses. -/
theorem constructor_iff {args : List Value} :
    Runs δ h (constructor kind r ctor nt args opts) h' (.ok fn) ↔
    ∃ params body, ∃ src : DynamicSource kind params body, ∃ mid endArgs approvedHeap p b e,
      Converted δ r h args.dropLast mid params ∧
      Runs δ mid (dynamicString r (args.getLast?.getD (.string JSString.empty))) endArgs (.ok body) ∧
      Runs δ endArgs (δ.host.ensureCompile (request r args.dropLast
        (args.getLast?.getD (.string JSString.empty)) src)) approvedHeap (.ok ()) ∧
      DynamicAccepted (sourceFeatures r opts) src p b e ∧
      Runs δ approvedHeap (instantiate kind r (nt.getD ctor) src.full p b) h' (.ok fn) := by
  have shape : constructor kind r ctor nt args opts =
      create kind r ctor nt args.dropLast (args.getLast?.getD (.string JSString.empty)) opts := by
    cases kind <;> rfl
  rw [shape,Success.create_iff]
  constructor
  · rintro ⟨ps,t,source,m,a,z,p,b,e,conv,code,permit,ok,_,run⟩
    exact ⟨ps,t,source,m,a,z,p,b,e,conv,code,permit,ok,run⟩
  · rintro ⟨ps,t,source,m,a,z,p,b,e,conv,code,permit,ok,run⟩
    exact ⟨ps,t,source,m,a,z,p,b,e,conv,code,permit,ok,translated ok,run⟩

end Ecma262.Runtime.DynamicCoverage
