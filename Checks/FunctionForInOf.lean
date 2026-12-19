import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf.Annex
import Ecma262.Runtime.SourceTest

namespace Checks.FunctionForInOf
open Ecma262 Grammar Runtime SourceCode ExpressionCoverage FunctionLists

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

private def body : Node → Bool
  | .production .Statement _ _ [.production .VariableStatement ..] => true
  | y => Jumps.arm true y

/-- Require the Return grammar parameter. A top-level script loop
cannot serve as a witness for a function-body loop. -/
def target (legacy : Bool) : Node → Bool
  | .production .Statement _ _ [.production .BreakableStatement _ _
      [.production .IterationStatement _ _ [.production .ForInOfStatement ts ρ xs]]] =>
    ρ .Return &&
      (if legacy then Flow.ForInOf.Annex.header ts ρ xs else Flow.ForInOf.header ts ρ xs) &&
      xs.all (fun y => y.symbol != some .Statement || body y)
  | _ => false

def extension (legacy : Bool) : Node → Bool := Node.fold fun x below => target legacy x || below.any id

variable {legacy : Bool}

theorem locate {n : Node} (pass : extension legacy n = true) : ∃ x, Within n x ∧ target legacy x = true := by
  have eq : (target legacy n || n.children.any (extension legacy)) = true := by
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
    (yes : SourceTest.checkTree entry (extension legacy) features src budget = some true) :
    ∃ n x, Accepted entry features src n ∧ Within n x ∧ x.symbol = some .Statement ∧
      Jumps.Safe false x ∧ ∀ (ctx : Context), ParameterOperands.Supply ctx x →
        (legacy = true → Flow.ForInOf.Annex.enabled ctx = true) → Valid ctx x →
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
      suffices safe : ∀ t e ns, Node.production .Statement t e ns ∈ xs →
          Jumps.Safe true (.production .Statement t e ns) by
        cases legacy
        · exact Flow.ForInOf.safe good safe
        · exact Flow.ForInOf.Annex.safe good safe
      intro t e ns m
      have yes := ready _ _ _ m
      unfold body at yes
      split at yes
      · rename_i eq; cases eq; exact fun _ _ _ => rfl
      · exact (Jumps.arm_of_test yes).closed
    · intro ctx s permitted valid path tail
      suffices children : Flow.ForInOf.Children ctx (.production .Statement ts ρ [.production .BreakableStatement br φ
          [.production .IterationStatement it κ [.production .ForInOfStatement us σ xs]]]) xs by
        cases legacy
        · exact Flow.ForInOf.compiled s (StaticSeries.lexical_checked (Ecma262.Runtime.CheckedTree.of_accepted ok) pos) (.self _) valid good path tail children
        · exact Flow.ForInOf.Annex.compiled s (StaticSeries.lexical_checked (Ecma262.Runtime.CheckedTree.of_accepted ok) pos) (permitted rfl) (.self _) valid good path tail
            (fun a α ys mem i t site v => Flow.ForInOf.Annex.ordinary (children a α ys mem i t site v))
      intro t e ns m path tail loc sub
      have yes := ready _ _ _ m
      unfold body at yes
      split at yes
      · rename_i eq; cases eq
        exact Flow.var s loc sub path tail
      · exact Flow.old s loc sub yes path tail
  · contradiction

def read (entry : Entry) (src : String) :=
  SourceTest.checkTree entry (extension false) {} (src.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩)

-- Each of the three target classes in every iteration mode.
#guard read .script "function f(){for(k in o)return k;}" == some true
#guard read .script "function f(){for(var k in o)var k;}" == some true
#guard read .script "function f(){for(const k in o)break;}" == some true
#guard read .script "function f(){for([x] of a)continue;}" == some true
#guard read .script "function f(){for(var {x:y} of a)return y;}" == some true
#guard read .script "function f(){for(let [x,...y] of a)return y;}" == some true
#guard read .script "async function f(){for await(x of a)return x;}" == some true
#guard read .script "async function f(){for await(var [x] of a)break;}" == some true
#guard read .module "async function f(){for await(const x of a)continue;}" == some true

-- The lexical resource alternatives require an identifier.
#guard read .script "function f(){for(using x of a)break;}" == some true
#guard read .module "async function f(){for await(await using x of a)return x;}" == some true
#guard read .script "for(k in o)break;" == some false
#guard read .script "function f(){for(let k in o)var k;}" == none
#guard read .module "function f(){for(const [x,x] of a)break;}" == none

def initialized (entry : Entry) (web : Bool) (src : String) :=
  SourceTest.checkTree entry (extension true) {annexB := web}
    (src.toList.map fun c => ⟨c.val.toNat,by have := c.valid;omega⟩)

#guard initialized .script true "function f(){for(var k=g() in o)return k;}" == some true
#guard initialized .script true "function f(){for(var k=0 in o)var seen;}" == some true
#guard initialized .script false "function f(){for(var k=0 in o)break;}" == none
#guard initialized .script true "function f(){'use strict';for(var k=0 in o)break;}" == none
#guard initialized .module true "function f(){for(var k=0 in o)break;}" == none

end Checks.FunctionForInOf
