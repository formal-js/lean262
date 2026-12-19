import Ecma262.Runtime.StatementAudit.Hoistable.Empty
import Checks.ParameterErrors
import Checks.ClassSyntax
import Checks.Generators

namespace Checks.HoistableSupport
open Ecma262 Ecma262.Runtime Ecma262.Grammar Ecma262.Runtime.StatementAudit
open Hoistable ScriptSyntax
open Checks.ClassSyntax (binding bindingC className)
open Checks.Generators (asyncTok fn star lp rp lb rb)
open Checks.ParameterErrors (dots x bindingX)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def tokens (a g : Bool) : Grammar.Stream :=
  (if a then [asyncTok] else []) ++ [fn] ++ (if g then [star] else []) ++
  [binding,lp,dots,x,rp,lb,rb]

/-- The four generated declaration rules applied to a named function
with a rest binding. All suffixes include the closing parenthesis
and brace until the corresponding terminal has been consumed. -/
def parse (a g : Bool) : Parse {} (Hoistable.goal a g) [] (tokens a g) := by
  cases a <;> cases g
  case' false.false =>
    refine Derivation.call (part := tokens false false) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine .word (t := fn) rfl ?_
  case' false.true =>
    refine Derivation.call (part := tokens false true) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine .word (t := fn) rfl (.word (t := star) rfl ?_)
  case' true.false =>
    refine Derivation.call (part := tokens true false) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl ?_))
  case' true.true =>
    refine Derivation.call (part := tokens true true) (ts := []) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl .done
    refine .word (t := asyncTok) rfl (.noLT rfl (.word (t := fn) rfl (.word (t := star) rfl ?_)))
  all_goals
    refine bindingC (rest := [lp,dots,x,rp,lb,rb]) (.word (t := lp) rfl ?_)
    refine Derivation.call (part := [dots,x]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
      (.tail _ (.head _)) (by simp) ?_ rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
    · iterate 2
        refine Derivation.call (part := [dots,x]) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
          (.head _) (by simp) ?_ rfl .done
      exact .word (t := dots) rfl (bindingX .done)
    refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
    repeat refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
    exact .skip .done

theorem spelling (a g : Bool) :
    boundNames (root (parse a g)) = .ok [className] ∧
    SourceCode.checkFunction {} (root (parse a g)) = .ok () := by
  cases a <;> cases g <;> exact ⟨rfl,rfl⟩

theorem resolved (a g : Bool) : Plain (root (parse a g)) := by
  cases a <;> cases g
  · exact ⟨⟨false,false,_,_,[],_,[],⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,[],fun _ => false,⟨_,_,_⟩,_⟩,rfl,rfl,rfl,_,_,rfl⟩
  · exact ⟨⟨false,true,_,_,[],_,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,rfl,rfl,_,_,rfl⟩
  · exact ⟨⟨true,false,_,_,_,_,[],⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,rfl,rfl,_,_,rfl⟩
  · exact ⟨⟨true,true,_,_,_,_,_,⟨_,_,_⟩,_,⟨_,_,_⟩,_,_,_,_,⟨_,_,_⟩,_⟩,rfl,rfl,rfl,_,_,rfl⟩

theorem coverage (a g : Bool) (ok : SourceCode.Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s (Hoistable.goal a g)) (actual : s.tree = root (parse a g)) :
    Local r opts (config r (base r) n) y s :=
  local_plain ok req (by cases a <;> cases g <;> decide) (actual.symm ▸ resolved a g)

end Checks.HoistableSupport
