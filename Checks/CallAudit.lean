import Checks.PatternAudit
import Checks.Template

namespace Checks.CallAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime
open Checks.ClassSyntax (MatchNT lp rp className)
open Checks.PatternAudit (thisT lb rb rhs)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def opt : Token := {text := [63,46]}
def dot : Token := {text := [46]}
def c : Token := {text := [67]}
def nullT : Token := {text := [110,117,108,108]}
def ticks : Token := {text := [96,96]}

def thisMember : MatchNT .MemberExpression [thisT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [thisT] leaving rest
  exact .word (t := thisT) rfl .done

def nullMember : MatchNT .MemberExpression [nullT] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [nullT]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl .done
  prefixRule [nullT] leaving rest
  refine .token (t := nullT) ?_ .done
  firstRule (input nullT.text)
  exact .chars (ps := nullT.text) (ts := []) rfl .done

def thisDot : MatchNT .MemberExpression [thisT,dot,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT,dot,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  exact thisMember (rest := dot :: c :: rest) (.word rfl
    (.token (Checks.ASI.SourceCheck.letter 67 rfl .done) .done))

def emptyArgs : MatchNT .Arguments [lp,rp] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (.word rfl .done)) rfl next

def optCall : MatchNT .OptionalChain [opt,lp,rp] := by
  intro ρ args rest out body next
  exact Derivation.call (part := [opt,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word rfl (emptyArgs (rest := rest) .done)) rfl next

def optProperty : MatchNT .OptionalChain [opt,c] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [opt,c]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  exact .word rfl (.token (Checks.ASI.SourceCheck.letter 67 rfl .done) .done)

def optComputed : MatchNT .OptionalChain [opt,lb,thisT,rb] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [opt,lb,thisT,rb]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) (.word rfl (.word rfl ?_)) rfl next
  refine Derivation.call (part := [thisT]) (ts := rb :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  exact Checks.PatternAudit.thisRhs (rest := rb :: rest) .done

def addCall {xs : Stream} (chain : MatchNT .OptionalChain xs) :
    MatchNT .OptionalChain (xs ++ [lp,rp]) := by
  intro ρ args rest out body next
  refine Derivation.call (part := xs ++ [lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl next
  rw [List.append_assoc]
  exact chain (emptyArgs (rest := rest) .done)

def optional {xs ys : Stream} (base : MatchNT .MemberExpression xs)
    (chain : MatchNT .OptionalChain ys) : MatchNT .LeftHandSideExpression (xs ++ ys) := by
  intro ρ args rest out body next
  refine Derivation.call (part := xs ++ ys) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.head _))) (by simp) ?_ rfl next
  prefixRule (xs ++ ys) leaving rest
  rw [List.append_assoc]
  exact base (chain .done)

def emptyTemplate : MatchNT .TemplateLiteral [ticks] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [ticks]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := ticks) ?_ .done) rfl next
  firstRule (input ticks.text)
  exact .chars (ps := [96]) (ts := input [96]) rfl
    (.skip (.chars (ps := [96]) (ts := []) rfl .done))

def dollarTicks : Token := {text := [96,36,96]}

def dollarTemplate : MatchNT .TemplateLiteral [dollarTicks] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [dollarTicks]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.token (t := dollarTicks) ?_ .done) rfl next
  firstRule (input dollarTicks.text)
  refine .chars (ps := [96]) (ts := input [36,96]) rfl (.take ?_)
  refine Derivation.call (part := input [36]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.chars (ps := [96]) (ts := []) rfl .done)
  refine Derivation.call (part := input [36]) (ts := input [96]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.skip .done)
  exact .chars (ps := [36]) (ts := input [96]) rfl (.look rfl .done)

def taggedWith {t : Token} (literal : MatchNT .TemplateLiteral [t]) :
    MatchNT .LeftHandSideExpression [thisT,dot,c,t] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [thisT,dot,c,t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  prefixRule [thisT,dot,c,t] leaving rest
  refine Derivation.call (part := [thisT,dot,c,t]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.head _)))) (by simp) ?_ rfl .done
  exact thisDot (rest := t :: rest) (literal (rest := rest) .done)

def rhsExpr {xs : Stream} (lhs : MatchNT .LeftHandSideExpression xs) :
    MatchNT .AssignmentExpression xs := by
  intro ρ args rest out body next
  refine Derivation.call (part := xs) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 15 prefixRule xs leaving rest
  exact lhs (rest := rest) .done

def concise {xs : Stream} (lhs : MatchNT .LeftHandSideExpression (thisT :: xs)) :
    Parse {} .ConciseBody [.on .In] (thisT :: xs) := by
  unfold Parse
  rw [← List.append_nil (thisT :: xs)]
  firstRule (thisT :: xs)
  refine .look rfl ?_
  firstRule (thisT :: xs)
  exact rhsExpr lhs (rest := []) .done

def expr {xs : Stream} (lhs : MatchNT .LeftHandSideExpression xs) :
    Parse {} .Expression [.on .In] xs := by
  unfold Parse
  rw [← List.append_nil xs]
  firstRule xs
  exact rhsExpr lhs (rest := []) .done

variable (r : Realm)

/-- Even the computed key's this-binding lookup is skipped. The call
and its argument processing are part of the same short-circuited chain. -/
theorem null_short_circuit :
    ∃ code, ScriptSyntax.translateBody r {} {} (root (expr (optional nullMember (addCall optComputed)))) =
      .ok (.expr {code}) ∧ code.denote r = .done (.value .undefined) := ⟨_,rfl,rfl⟩

def property (strict : Bool) : Evaluation := do
  let ref ← (do return evaluatePropertyAccessWithIdentifierKey (← evalValue r (rhs.eval r)) className strict)
  return .ref ref

def method (tail : Bool) := optionalChain r (property r true) (.call (.done []) tail) []

theorem optional_method_tail :
    ∃ c, ScriptSyntax.translateBody r {strict := true} {} (root (concise (optional thisDot optCall))) =
      .ok (.body {code := .return c}) ∧ c.denote r = method r true := ⟨_,rfl,rfl⟩

def guarded (tail : Bool) :=
  optionalChain r (rhs.eval r) (.named className true) [.call (.done []) tail]

theorem guarded_receiver_tail :
    ∃ c, ScriptSyntax.translateBody r {strict := true} {}
      (root (concise (optional thisMember (addCall optProperty)))) =
      .ok (.body {code := .return c}) ∧ c.denote r = guarded r true := ⟨_,rfl,rfl⟩

theorem inner_call_is_not_tail :
    ∃ c, ScriptSyntax.translateBody r {strict := true} {}
      (root (concise (optional thisMember (addCall (addCall optProperty))))) =
      .ok (.body {code := .return c}) ∧ c.denote r = optionalChain r (rhs.eval r) (.named className true)
        [.call (.done []) false,.call (.done []) true] := ⟨_,rfl,rfl⟩

def tagSite := 1 :: List.replicate 20 0

def taggedMethod : Evaluation := do
  let site := TemplateSite.mk (← currentContext).templateRoot tagSite
  taggedTemplate r (property r true) site [Checks.Template.empty] [] true

theorem tagged_method_tail :
    ∃ c, ScriptSyntax.translateBody r {strict := true} {} (root (concise (taggedWith emptyTemplate))) =
      .ok (.body {code := .return c}) ∧ c.denote r = taggedMethod r := ⟨_,rfl,rfl⟩

variable {δ : Dispatch} {h h₁ h₂ h₃ : Heap} {obj fn : ObjectId} {cell : Cell} {answer : Value}

/-- `this?.C()` keeps the receiver through ChainEvaluation. The caller's
frame is still live at lookup and absent when the callee is invoked. -/
theorem guarded_call
    (receiver : Runs δ h (rhs.eval r) h₁ (.ok (.value (.object obj))))
    (lookup : Executes δ h₁ (.invoke obj (.get (.str className) (.object obj))) h₂ (.ok (.object fn)))
    (live : h₂.objects fn = some {cell with callable := true})
    (called : Executes δ {h₂ with contexts := releaseTop h₂.contexts}
      (.invoke fn (.call (.object obj) [])) h₃ (.ok answer)) :
    Runs δ h (guarded r true) h₃ (.ok (.value answer)) := by
  apply Runs.bind_normal receiver
  exact .step lookup (.step (.read live) (.step .contexts
    (.step .replaceContexts (.step (.read live) (.step called .done)))))

/-- `this.C?.()` tests the result of the getter, not its base. -/
theorem null_method
    (receiver : Runs δ h (property r true) h₁
      (.ok (.ref (evaluatePropertyAccessWithIdentifierKey (.object obj) className true))))
    (lookup : Executes δ h₁ (.invoke obj (.get (.str className) (.object obj))) h₂ (.ok .null)) :
    Runs δ h (method r true) h₂ (.ok (.value .undefined)) := by
  apply Runs.bind_normal receiver
  exact .step lookup .done

def emptyTag := expr (taggedWith emptyTemplate)
def dollarTag := expr (taggedWith dollarTemplate)
def dollar : TemplatePart := ⟨some (lit "$"),lit "$"⟩
def exprSite := 1 :: List.replicate 19 0

def standalone (p : TemplatePart) : Evaluation := do
  let site := TemplateSite.mk (← currentContext).templateRoot exprSite
  taggedTemplate r (property r false) site [p] [] false

theorem empty_tag_site :
    ScriptSyntax.expressionRefined r {} emptyTag (root emptyTag) ⟨.unchanged,rfl⟩ =
      .ok (standalone r Checks.Template.empty) := by rfl

theorem dollar_tag_site :
    ScriptSyntax.expressionRefined r {} dollarTag (root dollarTag) ⟨.unchanged,rfl⟩ =
      .ok (standalone r dollar) := by rfl

theorem distinct_raw : Checks.Template.empty.raw ≠ dollar.raw := by decide

/-- Independent parses in the same ambient execution context need distinct
roots, even when the two expression trees have the same shape. Without one,
the second tag is passed the first template's object, regardless of its text. -/
theorem same_context_cache_hit {ctx : ExecutionContext} {template : ObjectId}
    (context : h.contexts.head? = some ctx)
    (receiver : Runs δ h (property r false) h₁
      (.ok (.ref (evaluatePropertyAccessWithIdentifierKey (.object obj) className false))))
    (lookup : Executes δ h₁ (.invoke obj (.get (.str className) (.object obj))) h₂ (.ok (.object fn)))
    (seen : h₂.templates r.identity ⟨ctx.templateRoot,exprSite⟩ = some template)
    (live : h₂.objects fn = some {cell with callable := true})
    (called : Executes δ h₂ (.invoke fn (.call (.object obj) [.object template])) h₃ (.ok answer))
    (part : TemplatePart) :
    Runs δ h (standalone r part) h₃ (.ok (.value answer)) := by
  have current : Runs δ h currentContext h (.ok ctx) := by
    refine .step .contexts ?_
    change Runs δ h (required h.contexts.head?) h (.ok ctx)
    rw [context]
    exact .step .resolve .done
  apply Runs.bind_normal current
  apply Runs.bind_normal receiver
  refine .step lookup (.step .templateObject ?_)
  rw [seen]
  exact .step (.read live) (.step (.read live) (.step called .done))

/-- The fragment API can distinguish simultaneous occurrences in one
shared tree. Reusing a fragment deliberately reuses its path. -/
theorem fragment_path (path : List Nat) :
    ScriptSyntax.expressionRefined r {} dollarTag (root dollarTag) ⟨.unchanged,rfl⟩ path =
      .ok (do
        let site := TemplateSite.mk (← currentContext).templateRoot (exprSite ++ path)
        taggedTemplate r (property r false) site [dollar] [] false) := by rfl

theorem empty_source_fresh {source : Source} {out : Outcome Operand}
    (parsed : ASI.RefinedText {annexB := r.browser} .Expression [.on .In] source (root emptyTag))
    (steps : Runs δ h (ScriptSyntax.withFreshTemplateRoot (standalone r Checks.Template.empty)) h₁ out) :
    Runs δ h (ScriptSyntax.evaluateExpression r {} {} [.on .In] source) h₁ out :=
  .step (.parse parsed) steps

theorem dollar_source_fresh {source : Source} {out : Outcome Operand}
    (parsed : ASI.RefinedText {annexB := r.browser} .Expression [.on .In] source (root dollarTag))
    (steps : Runs δ h (ScriptSyntax.withFreshTemplateRoot (standalone r dollar)) h₁ out) :
    Runs δ h (ScriptSyntax.evaluateExpression r {} {} [.on .In] source) h₁ out :=
  .step (.parse parsed) steps

/-- Observe the root available at closure creation in two successive
parses and verify that only the counter changes on return. -/
def activeRoot : Program Nat := do return (← currentContext).templateRoot

theorem two_parses {ctx : ExecutionContext} {rest : ContextStack}
    (initial : h.contexts = ctx :: rest) :
    Runs δ h (do
        let a ← ScriptSyntax.withFreshTemplateRoot activeRoot
        let b ← ScriptSyntax.withFreshTemplateRoot activeRoot
        return (a,b))
      {h with dynamicRootCount := h.dynamicRootCount + 2}
      (.ok (2*h.dynamicRootCount+1,2*(h.dynamicRootCount+1)+1)) := by
  refine .step .contexts ?_
  rw [initial]
  refine .step .newTemplateRoot (.step .replaceTop (.step .contexts (.step .resolve
    (.step .contexts ?_))))
  simp only [Program.bind,beq_self_eq_true,ite_true]
  refine .step .replaceTop (.step .contexts (.step .newTemplateRoot (.step .replaceTop
    (.step .contexts (.step .resolve (.step .contexts ?_))))))
  simp only [Program.bind,beq_self_eq_true,ite_true]
  refine .step .replaceTop ?_
  simp only [initial,List.tail_cons]
  rw [← initial]
  exact .done

theorem abrupt_restores {ctx : ExecutionContext} {rest : ContextStack}
    (initial : h.contexts = ctx :: rest) (e : Abrupt) :
    Runs δ h (ScriptSyntax.withFreshTemplateRoot (Program.fail (α := Operand) e))
      {h with dynamicRootCount := h.dynamicRootCount + 1} (.error e) := by
  refine .step .contexts ?_
  rw [initial]
  refine .step .newTemplateRoot (.step .replaceTop (.step .contexts ?_))
  simp only [Program.bind,beq_self_eq_true,ite_true]
  refine .step .replaceTop ?_
  simp only [initial,List.tail_cons]
  rw [← initial]
  exact .done

open Checks.ASI.SourceCheck (letter longer)

def evalToken : Token := {text := [101,118,97,108]}

def evalMember : MatchNT .MemberExpression [evalToken] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [evalToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine Derivation.call (part := [evalToken]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule [evalToken] leaving rest
  refine Derivation.call (part := [evalToken]) (ts := rest) (r := ⟨[],_,.exclude ReservedWord⟩)
    (.head _) (by simp) (.token (t := evalToken) ?_ .done) rfl .done
  exact longer (longer (longer (letter 101 rfl) 118 rfl) 97 rfl) 108 rfl .done

def evalCall : MatchNT .LeftHandSideExpression [evalToken,lp,rp] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [evalToken,lp,rp]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl next
  iterate 2 prefixRule [evalToken,lp,rp] leaving rest
  exact evalMember (rest := lp :: rp :: rest) (emptyArgs (rest := rest) .done)

def evalRef : Evaluation := do return .ref (← resolveBinding (lit "eval") false)

variable {env : EnvId}

theorem direct_eval_empty
    (resolve : Runs δ h evalRef h₁ (.ok (.ref ⟨.binding env (lit "eval"),false⟩)))
    (read : Runs δ h₁ (readOperand r (.ref ⟨.binding env (lit "eval"),false⟩)) h₂
      (.ok (.object r.evalFunction,.ref ⟨.binding env (lit "eval"),false⟩))) :
    ∃ p, Syntax.expression r false (expr evalCall) = .ok p ∧
      Runs δ h p h₂ (.ok (.value .undefined)) := by
  refine ⟨_,rfl,?_⟩
  apply Runs.bind_normal resolve
  apply Runs.bind_normal read
  simp only [beq_self_eq_true]
  exact .done

/-- Optional eval takes the ordinary call path, including WithBaseObject. -/
theorem optional_eval_indirect {e : Environment}
    (resolve : Runs δ h evalRef h₁ (.ok (.ref ⟨.binding env (lit "eval"),false⟩)))
    (read : Runs δ h₁ (readOperand r (.ref ⟨.binding env (lit "eval"),false⟩)) h₂
      (.ok (.object r.evalFunction,.ref ⟨.binding env (lit "eval"),false⟩)))
    (found : h₂.envs env = some e)
    (live : h₂.objects r.evalFunction = some {cell with callable := true})
    (called : Executes δ h₂ (.invoke r.evalFunction (.call e.withBaseObject [])) h₃ (.ok answer)) :
    ∃ p, Syntax.expression r false (expr (optional evalMember optCall)) = .ok p ∧
      Runs δ h p h₃ (.ok (.value answer)) := by
  refine ⟨_,rfl,?_⟩
  apply Runs.bind_normal resolve
  apply Runs.bind_normal read
  exact .step (.readEnv found) (.step (.read live) (.step (.read live) (.step called .done)))

end Checks.CallAudit
