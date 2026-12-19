module

public import Ecma262.Runtime.ExpressionCoverage.StaticSeries
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Nested.Inputs
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Disposal

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
open Grammar ScriptSyntax LoopAudit
open DeclarationAudit (children_cons children_nil terminal)
open Classes (strict)
open Classes.StaticBlocks (Closed assemble)
open Objects (Gives)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {root x list code : Node} {path : List Nat}
    {ts us : Stream} {ρ σ : Env} {parts : List ScriptBody}

def sectionBody (ts : Stream) (ρ : Env) (us : Stream) (σ : Env) (list : Node) :=
  Node.production .ClassStaticBlockBody ts ρ [.production .ClassStaticBlockStatementList us σ [list]]

/-- Added non-empty blocks. Return is excluded by the static block
grammar independently of its treatment in the shared function list. -/
def extended := FunctionLists.Nested.blockItems FunctionLists.Nested.accepts

def simple (x : Node) := StaticSeries.simple x || extended x

def Simple (root : Node) : Prop :=
  ∀ x, Below root x → x.symbol = some .ClassStaticBlock → simple x = true

theorem old (h : StaticSeries.simple x = true) : simple x = true :=
  Bool.or_eq_true_iff.mpr (.inl h)

theorem Simple.old (h : StaticSeries.Simple root) : Simple root :=
  fun _ loc tag => Resources.old (h _ loc tag)

theorem Simple.down (h : Simple root) (loc : Within root x) : Simple x :=
  fun _ pos => h _ (loc.below pos)

theorem absent (h : root.contains .ClassStaticBlock = false) : Simple root :=
  Simple.old (StaticSeries.absent h)

structure Filled (ctx : Context) (code : Node) (path : List Nat) (parts : List ScriptBody) : Prop where
  valid : Valid ctx code
  items : ∃ ts ρ us σ list, code = sectionBody ts ρ us σ list ∧
    FunctionLists.Result ctx list (0::0::path) false parts
  compiled : Gives ctx path code (.body (.list parts))

theorem filled (children : FunctionLists.Supplied (strict ctx) FunctionLists.Nested.accepts code) (v : Valid (strict ctx) code)
    (auth : FunctionLists.Nested.Site (strict ctx) code)
    (form : code = sectionBody ts ρ us σ list)
    (yes : FunctionLists.items FunctionLists.Nested.accepts list = true) (path : List Nat) :
    ∃ parts, Filled (strict ctx) code path parts := by
  subst code
  have loc : Within (sectionBody ts ρ us σ list) list := ⟨[0,0],rfl⟩
  have child := v.child (.head _) (fun _ => rfl)
  have valid : Valid (strict ctx) list := child.child (.head _) (fun _ => rfl)
  obtain ⟨ps,built⟩ := FunctionLists.compile_list children
    yes loc valid (0::0::path) false
  have ok := auth.cert.labels (.self _) (.inr rfl)
  have lower : Gives (strict ctx) (0::path) (.production .ClassStaticBlockStatementList us σ [list])
      (.body (.list ps)) :=
    assemble (ctx := strict ctx) (k := .ClassStaticBlockStatementList) (by decide) trivial
      (children_cons built.run children_nil) rfl
  exact ⟨_,v,⟨_,_,_,_,_,rfl,built⟩,assemble (ctx := strict ctx) (k := .ClassStaticBlockBody)
    (by decide) ok (children_cons lower children_nil) rfl⟩

structure Additional (ctx : Context) (x code : Node) : Prop where
  site : x.children[2]? = some code
  bodies : ∀ path, ∃ parts, Filled ctx code path parts
  compiled : ∀ path, Gives ctx path x (.member (.block code path))

theorem additional (p : Input (strict ctx) .ClassStaticBlock x)
    (yes : extended x = true) (children : FunctionLists.Supplied (strict ctx) FunctionLists.Nested.accepts x)
    (auth : FunctionLists.Nested.Site (strict ctx) x) :
    ∃ code, Additional (strict ctx) x code := by
  unfold extended FunctionLists.Nested.blockItems at yes
  split at yes
  · have every := filled (fun z sub => children z (((Within.self _).child (.tail _ (.tail _ (.head _)))).position.trans sub))
      (p.valid.child (.tail _ (.tail _ (.head _))) (fun _ => rfl))
      (auth.down (child (.tail _ (.tail _ (.head _)))).position) rfl yes
    refine ⟨_,rfl,every,?_⟩
    intro path
    obtain ⟨_,built⟩ := every (2::path)
    exact assemble (ctx := strict ctx) (k := .ClassStaticBlock) (by decide) trivial
      (children_cons terminal (children_cons terminal
        (children_cons built.compiled (children_cons terminal children_nil)))) rfl
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources
