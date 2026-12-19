import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
import Ecma262.Runtime.SourceTest

namespace Checks.FunctionClassic
open Ecma262 Grammar Runtime SourceCode ExpressionCoverage FunctionLists

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

private def body : Node → Bool
  | .production .Statement _ _ [.production .VariableStatement ..] => true
  | y => Jumps.arm true y

/-- Require the Return grammar parameter. A top-level script loop
cannot serve as a witness for a function-body loop. -/
def target : Node → Bool
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production .ForStatement ts ρ xs]]] =>
    ρ .Return && Flow.Classic.header ts ρ xs &&
      xs.all (fun y => y.symbol != some .Statement || body y)
  | _ => false

def extension : Node → Bool := Node.fold fun x below => target x || below.any id

theorem locate {n : Node} (pass : extension n = true) : ∃ x, Within n x ∧ target x = true := by
  have eq : (target n || n.children.any extension) = true := by
    unfold extension at *
    cases n <;> rw [Node.fold] at pass <;>
      simp only [Supplemental.fold_children,List.any_map,Function.comp_def,id_eq,Node.children] at pass ⊢ <;>
      exact pass
  rcases Bool.or_eq_true_iff.mp eq with found|more
  · exact ⟨n,.self _,found⟩
  · obtain ⟨y,mem,inside⟩ := List.any_eq_true.mp more
    obtain ⟨x,pos,h⟩ := locate inside
    exact ⟨x,(child mem).position.trans pos,h⟩
termination_by sizeOf n
decreasing_by exact (child mem).smaller

theorem witness {entry : Entry} {features : Features} {src : Source} {budget : Nat}
    (yes : SourceTest.checkTree entry extension features src budget = some true) :
    ∃ n x, Accepted entry features src n ∧ Within n x ∧ x.symbol = some .Statement ∧
      Jumps.Safe false x ∧ ∀ (ctx : Context), ParameterOperands.Supply ctx x → Valid ctx x →
        ∀ path tail, Flow.Branch ctx false x path tail := by
  obtain ⟨n,ok,pass⟩ := SourceTest.check_some.mp yes
  obtain ⟨x,pos,test⟩ := locate pass
  unfold target at test
  split at test
  · rename_i ts ρ br φ it κ us σ xs
    obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp test
    have good := (Bool.and_eq_true_iff.mp both).2
    have ready : ∀ t e ns, Node.production .Statement t e ns ∈ xs →
        body (.production .Statement t e ns) = true := by
      intro t e ns m
      exact List.all_eq_true.mp all _ m
    refine ⟨_,_,ok,pos,rfl,?_,?_⟩
    · intro q l _
      apply Jumps.loop_closed _ q l
      apply Flow.Classic.safe good
      intro t e ns m
      have yes := ready _ _ _ m
      unfold body at yes
      split at yes
      · rename_i eq; cases eq; exact fun _ _ _ => rfl
      · exact (Jumps.arm_of_test yes).closed
    · intro ctx s valid path tail
      apply Flow.Classic.compiled s (StaticSeries.lexical_checked (Ecma262.Runtime.CheckedTree.of_accepted ok) pos) (.self _) valid good path tail
      intro t e ns m path loc sub
      have yes := ready _ _ _ m
      unfold body at yes
      split at yes
      · rename_i eq; cases eq
        exact Flow.var s loc sub path tail
      · exact Flow.old s loc sub yes path tail
  · contradiction

def read (entry : Entry) (src : String) :=
  SourceTest.checkTree entry extension {} (src.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩)

#guard read .script "function f(){for(;;)break;}" == some true
#guard read .script "function f(x){for(x=0;x<n;++x) if(!x)continue;else return g(x);}" == some true
#guard read .script "function f(){for(var i=0,j=2;i<j;++i) var i,saved=i;}" == some true
#guard read .script "function f(){for(var [a,...rest]=xs;;)return rest;}" == some true
#guard read .script "function f(){for(let {x,y=0}=o; x>y;)return g(x);}" == some true
#guard read .script "const f=()=>{for(const x=1;;)return x;};" == some true
#guard read .module "export default function(){for(using file=open();;)return file.read();}" == some true
#guard read .module "export async function f(){for(await using x=await open();; ) return await g(x);}" == some true
#guard read .script "for(;;)break;" == some false
#guard read .script "function f(){for(let x=1;;)var x;}" == none
#guard read .module "function f(){for(const [x,x]=y;;)break;}" == none
#guard read .module "function f(){for(;;)break missing;}" == none

end Checks.FunctionClassic
