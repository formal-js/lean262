import Ecma262.Grammar.Chart.StableGoal
import Ecma262.Runtime.ParameterAudit
import Checks.ParameterErrors
import Checks.PatternAudit
import Checks.Declarations
import Checks.Arrow

namespace Checks.ParameterAudit
open Ecma262 Ecma262.Runtime Ecma262.Grammar
open Ecma262.Runtime.ParameterAudit
open Checks.ParameterErrors (MatchNT x comma left right bindingX appendParam)
open Checks.PatternAudit (thisT thisRhs rhs)
open Checks.ClassSyntax (binding bindingC className eqToken)
open Checks.Declarations (lp rp)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def init : MatchNT .Initializer [eqToken,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [eqToken,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact .word (t := eqToken) rfl (thisRhs (rest := rest) .done)

def defaultX : MatchNT .SingleNameBinding [x,eqToken,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x,eqToken,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  exact bindingX (rest := eqToken::thisT::rest) (.take (init (rest := rest) .done))

def firstDefault : MatchNT .FormalParameterList [x,eqToken,thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [x,eqToken,thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule [x,eqToken,thisT] leaving rest
  exact defaultX (rest := rest) .done

def paramC : MatchNT .FormalParameter [binding] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [binding]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule [binding] leaving rest
  exact bindingC (.skip .done)

def tokens := [x,eqToken,thisT,comma,binding]

def defaults : Parse {} .FormalParameters [] tokens := by
  exact Derivation.call (part := tokens) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (appendParam firstDefault paramC (rest := []) .done)
    rfl .done

def params (_r : Realm) := [Parameter.mk (lit "x") (some rhs.code) false, Parameter.mk className none false]

variable (r : Realm)

theorem default_before_plain :
    ScriptSyntax.translateBody r {} {} (root defaults) = .ok (.params (params r)) ∧
    expectedArgumentCount (root defaults) = 0 ∧ containsExpression (params r) = true ∧
    parameterNames (params r) = [lit "x",className] ∧ SourceCode.simpleParameters (root defaults) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem compiled_defaults (path : List Nat) :
    ∃ ps, Translation r {} {} path .FormalParameters (root defaults) ps := by
  apply translated_parse defaults (by decide) rfl
  repeat' first | exact True.intro | exact ⟨lit "x",rfl,rfl⟩ | exact ⟨className,rfl,rfl⟩
                | exact ⟨rhs,rfl⟩ | apply And.intro

def objectDefault : Parse {} .FormalParameters [] [left,x,eqToken,thisT,right] := by
  refine Derivation.call (part := [left,x,eqToken,thisT,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  iterate 2 firstRule [left,x,eqToken,thisT,right]
  refine Derivation.call (part := [left,x,eqToken,thisT,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  refine Derivation.call (part := [left,x,eqToken,thisT,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  refine Derivation.call (part := [left,x,eqToken,thisT,right]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (.word (t := left) rfl ?_) rfl .done
  refine Derivation.call (part := [x,eqToken,thisT]) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip (.word (t := right) rfl .done))
  prefixRule [x,eqToken,thisT] leaving [right]
  exact defaultX (rest := [right]) .done

def summary (tree : Node) :=
  match ScriptSyntax.translateBody r {} {} tree with
  | .ok (.params ps) => some (parameterNames ps,simpleParameters ps,containsExpression ps,count ps)
  | _ => none

/-- In `{x=this}`, the default belongs to the property binding. -/
theorem default_inside_pattern :
    expectedArgumentCount (root objectDefault) = 1 ∧
    summary r (root objectDefault) = some ([lit "x"],false,true,1) := ⟨rfl,rfl⟩

def refined := Node.production .ArrowParameters Checks.Declarations.args Checks.Declarations.off
    [root Checks.Declarations.supplemental]

theorem refine_rest : FullyRefines {} (root Checks.Declarations.covered) refined :=
  ⟨.arrow _ rfl Checks.Declarations.supplemental .unchanged,rfl⟩

theorem arrow_rest :
    expectedArgumentCount refined = 0 ∧
    ScriptSyntax.translateBody r {} {} refined =
      .ok (.params [.mk Checks.Declarations.y none true]) ∧
    summary r refined = some ([Checks.Declarations.y],false,false,0) := ⟨rfl,rfl,rfl⟩

def asyncT : Token := {text := [97,115,121,110,99]}
def asyncHead : Parse {} .AsyncArrowHead [] (asyncT :: lp :: (tokens ++ [rp])) := by
  firstRule (asyncT :: lp :: (tokens ++ [rp]))
  refine .word (t := asyncT) rfl (.noLT rfl ?_)
  firstRule (lp :: (tokens ++ [rp]))
  refine .word (t := lp) rfl ?_
  refine Derivation.call (part := tokens) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := rp) rfl .done)
  exact Derivation.call (part := tokens) (ts := [rp]) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (appendParam firstDefault paramC (rest := [rp]) .done)
    rfl .done

theorem async_defaults :
    ScriptSyntax.translateBody r {} {} (root asyncHead) = .ok (.params (params r)) ∧
    expectedArgumentCount (root asyncHead) = 0 ∧
    boundNames (root asyncHead) = .ok [lit "x",className] := ⟨rfl,rfl,rfl⟩

def unique : Parse {} .UniqueFormalParameters [] [x,comma,x] := by
  firstRule [x,comma,x]
  exact Derivation.call (part := [x,comma,x]) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) (Checks.ParameterErrors.duplicate .done) rfl .done

theorem unique_error (strict : Bool) (path : List Nat) (body : Node) :
    ScriptSyntax.translateBody r {strict} {} (root unique) path = .error .syntaxError ∧
    SourceCode.checkParameters strict true (root unique) body = .error .syntaxError := by
  let cfg : Config := {strict}
  obtain ⟨ps,result⟩ := translated_parse (r := r) (cfg := cfg) (opts := {}) (path := path)
    unique (by decide) rfl (by
      cases strict <;> repeat' first | exact True.intro | exact ⟨lit "x",rfl,rfl⟩ | apply And.intro)
  have names := result.names
  change Except.ok [lit "x",lit "x"] = Except.ok (parameterNames ps) at names
  have dupe : ¬(parameterNames ps).Nodup := by
    rw [← Except.ok.inj names]
    simp
  refine ⟨result.rejected.mpr ⟨rfl,dupe⟩,?_⟩
  obtain ⟨f,tree,facts⟩ := result.metadata
  rw [tree]
  exact facts.requires_unique cfg.strict dupe

theorem local_strict (body : Node) (directive : hasUseStrictDirective body = true) :
    SourceCode.checkParameters false false (root defaults) body = .error .syntaxError := by
  unfold SourceCode.checkParameters
  rw [directive]
  rfl

namespace Direct
open Checks.ASI.SourceCheck (letter notD excluded)

def d : Token := ⟨[100],false,[]⟩

def arrow : Parse {} .ArrowParameters [] [d] := by
  iterate 2 firstRule [d]
  refine Derivation.call (part := [d]) (ts := []) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := d) ?_ .done) rfl .done
  exact letter 100 rfl .done

theorem excludes (bad : nt ∈ excluded) : ¬lexical {} nt [100] [] := by
  rintro ⟨p⟩
  exact notD p (List.contains_iff_mem.mpr bad) (tail := []) rfl

theorem longest (goal : Goal) : Longest {} goal [100] [100] [] := by
  refine ⟨rfl,by decide,?_,fun _ _ => Nat.zero_le _,fun num => (excludes (by decide) num).elim⟩
  refine ⟨Derivation.call (part := input [100]) (ts := [])
    (r := ⟨[],[.call .CommonToken []],.always⟩) ?_ (by simp) ?_ rfl .done⟩
  · cases goal <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  refine Derivation.call (part := input [100]) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done
  exact letter 100 rfl .done

theorem source : ASI.RefinedText {} .ArrowParameters [] [100] (root arrow) := by
  obtain ⟨re,tail,context⟩ := Chart.StableGoal.context {} .ArrowParameters [] [] false
  have keep : ¬trivia {} [100] [] := by
    rintro (a|a|a|a|a) <;> exact excludes (by decide) a
  exact .parsed (gs := [(re,tail)]) (original := [d]) (marks := [false])
    (.emit (inserted := false) (marks := []) context (by intro e; contradiction)
      (longest _) keep (.eof (.inl rfl))) arrow
    (.copy (Checks.ASI.same_line _ _ _ _ _ rfl) .finish) ⟨.unchanged,rfl⟩

def slots (scope : EnvId) : FunctionSlots :=
  {Checks.Arrow.strictSlots scope with
    params := root arrow,
    sourceText := sourceText [d,Checks.Arrow.arrow,Checks.Arrow.lb,Checks.Arrow.rb]}

def code : FunctionCode := ⟨[.mk (lit "d") none false],{run := emptyStatement}⟩

theorem compiles (scope : EnvId) : compileFunction r (slots scope) {} = .ok code := by rfl

theorem arguments_for_source (δ : Dispatch) (fn : ObjectId) (scope : EnvId) (args : List Value) :
    ReferenceRecords.run δ (functionDeclarationInstantiation r fn (slots scope) code args) =
      ReferenceRecords.followed
        (ReferenceRecords.run δ (prepare r fn (slots scope) code args [lit "d"] true))
        fun env => ReferenceRecords.followed (arguments δ r args) fun it =>
          ReferenceRecords.followed (initializeList δ r true (some env) code.params it)
            fun _ => ReferenceRecords.run δ (afterBinding (slots scope) code [lit "d"] env) := by
  exact compiled_instantiation (δ := δ) fn args (names := [lit "d"]) source (.inr rfl)
    ⟨⟨lit "d",rfl,rfl⟩,trivial⟩ (compiles r scope) rfl

end Direct

end Checks.ParameterAudit
