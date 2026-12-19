import Ecma262.Runtime.ExpressionCoverage.Defining
import Checks.FunctionSupport

namespace Checks.FunctionDefining
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.ExpressionCoverage
open Ecma262.Runtime.ExpressionCoverage.Defining
open Checks.AtomSupport (input_of_parse valid)
open Checks.FunctionSupport (named namedTokens asyncGenerator context)
open Checks.Generators (fn star lp rp lb rb defaultTokens)
open Checks.ClassSyntax (keyword left right className)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def ordinary : Parse {} .PrimaryExpression [] Checks.FunctionDefinitionAudit.anonymousTokens := by
  refine Derivation.call (part := Checks.FunctionDefinitionAudit.anonymousTokens) (ts := [])
    (r := ⟨[],_,.always⟩) ?_ (by simp) Checks.FunctionDefinitionAudit.anonymous rfl .done
  iterate 5 apply List.Mem.tail
  exact .head _

def generator : Parse {} .PrimaryExpression [] [fn,star,lp,rp,lb,rb] := by
  refine Derivation.call (part := [fn,star,lp,rp,lb,rb]) (ts := [])
    (r := ⟨[],_,.always⟩) ?_ (by simp) Checks.Generators.anonymous rfl .done
  iterate 7 apply List.Mem.tail
  exact .head _

def classDef : Parse {} .PrimaryExpression [] [keyword,left,right] := by
  refine Derivation.call (part := [keyword,left,right]) (ts := [])
    (r := ⟨[],[.call .ClassExpression [.pass .Yield,.pass .Await]],.always⟩) ?_ (by simp) ?_ rfl .done
  · iterate 6 apply List.Mem.tail
    exact .head _
  refine Derivation.call (part := [keyword,left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.skip ?_)) rfl .done
  exact Derivation.call (part := [left,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.skip (.word rfl (.skip (.word rfl .done)))) rfl .done

def asyncFn : Parse {} .PrimaryExpression [] namedTokens := by
  refine Derivation.call (part := namedTokens) (ts := [])
    (r := ⟨[],_,.always⟩) ?_ (by simp) named rfl .done
  iterate 8 apply List.Mem.tail
  exact .head _

def asyncGen : Parse {} .PrimaryExpression [] defaultTokens := by
  refine Derivation.call (part := defaultTokens) (ts := [])
    (r := ⟨[],_,.always⟩) ?_ (by simp) asyncGenerator rfl .done
  iterate 9 apply List.Mem.tail
  exact .head _

def Handoff (r : Realm) (x : Node) (k : NT) (name : Option JSString) : Prop :=
  ∀ path, ∃ d : Definition, d.goal = k ∧
    ScriptSyntax.translateBody r (context r).cfg {} x path = .ok (.expr (d.expr name)) ∧
    (d.expr name).functionDefinition = true ∧ (d.expr name).hasName = name.isSome ∧
    (d.expr name).isAnonymousFunctionDefinition = name.isNone ∧
    ∀ δ inferred, ReferenceRecords.run δ (((d.expr name).rhs r).evaluate r inferred) =
      ReferenceRecords.run δ (d.instantiate r name
        (if name.isSome then none else inferred.map fun s => .inl (.str s)))

private theorem witnessed {r : Realm} {k : NT} {x y : Node} {name : Option JSString}
    (p : Input (context r) .PrimaryExpression x)
    (yes : direct x = true) (one : x.children = [y]) (sym : y.symbol = some k)
    (binding : ExpressionCoverage.Classes.binding y = name)
    (ready : ChildReady (context r) k y) : Handoff r x k name := by
  have all : Ready (context r) x := by
    intro z mem j _ input
    rw [one] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,_,_,rfl⟩ := input.shape
    have eq : j = k := Option.some.inj sym
    subst j
    exact ready
  intro path
  obtain ⟨z,d,shape,_,child,code⟩ := translated p yes all path
  have eq := (List.cons.inj (shape.symm.trans one)).1
  subst z
  rw [binding] at code
  obtain ⟨a,b,c⟩ := d.flags name
  exact ⟨d,Option.some.inj (child.source.goal.symm.trans sym),code,a,b,c,fun δ => d.rhs δ r name⟩

theorem all_five (r : Realm) :
    Handoff r (root ordinary) .FunctionExpression none ∧
    Handoff r (root generator) .GeneratorExpression none ∧
    Handoff r (root classDef) .ClassExpression none ∧
    Handoff r (root asyncFn) .AsyncFunctionExpression (some className) ∧
    Handoff r (root asyncGen) .AsyncGeneratorExpression none := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact witnessed (input_of_parse (ctx := context r) ordinary [] (valid rfl rfl))
      rfl rfl rfl rfl (Functions.ready_empty rfl ⟨_,_,rfl⟩ rfl)
  · exact witnessed (input_of_parse (ctx := context r) generator [] (valid rfl rfl))
      rfl rfl rfl rfl (Functions.ready_empty rfl ⟨_,_,rfl⟩ rfl)
  · exact witnessed (input_of_parse (ctx := context r) classDef [] (valid rfl rfl))
      rfl rfl rfl rfl (ExpressionCoverage.Classes.empty_tails rfl rfl)
  · exact witnessed (input_of_parse (ctx := context r) asyncFn [] (valid rfl rfl))
      rfl rfl rfl rfl (Functions.ready_empty rfl ⟨_,_,rfl⟩ rfl)
  · exact witnessed (input_of_parse (ctx := context r) asyncGen [] (valid rfl rfl))
      rfl rfl rfl rfl (Functions.ready_empty rfl ⟨_,_,rfl⟩ rfl)

end Checks.FunctionDefining
