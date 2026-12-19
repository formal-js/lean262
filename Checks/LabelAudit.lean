import Ecma262.Runtime.LabelAudit
import Checks.WhileAudit
import Checks.FunctionAudit

namespace Checks.LabelAudit
open Ecma262 Ecma262.Grammar Ecma262.Runtime Ecma262.Runtime.LabelAudit
open Checks.ClassSyntax (MatchNT binding bindingC semi className left right)
open Checks.ASI (lp rp whileTok falsity)
open Checks.LoopAudit (falseExpr)
open Checks.WhileAudit (brk labelC colon jump)
open Checks.Declarations (fn)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def again : Token := {text := [99,111,110,116,105,110,117,101], leading := [32]}
def cont : MatchNT .Statement [again,binding,semi] := by
  intro ρ args rest out body next
  refine Derivation.call (part := [again,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (by simp) ?_ rfl next
  refine Derivation.call (part := [again,binding,semi]) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  exact .word rfl (.noLT rfl (labelC (rest := semi :: rest) (.word rfl .done)))

variable {ts : Grammar.Stream}
def prefixLoop (ts : Grammar.Stream) := whileTok :: lp :: falsity :: rp :: ts
def loop (statement : MatchNT .Statement ts) : MatchNT .Statement (prefixLoop ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := prefixLoop ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by simp) ?_ rfl next
  prefixRule (prefixLoop ts) leaving rest
  refine Derivation.call (part := prefixLoop ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  prefixRule (prefixLoop ts) leaving rest
  exact .word rfl (.word rfl (falseExpr (rest := rp :: (ts ++ rest)) (.word rfl (statement .done))))

def block (statement : MatchNT .Statement ts) : MatchNT .Statement (left :: (ts ++ [right])) := by
  intro ρ args rest out body next
  refine Derivation.call (part := left :: (ts ++ [right])) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  iterate 2 prefixRule (left :: (ts ++ [right])) leaving rest
  rw [List.cons_append,List.append_assoc]
  refine .word rfl (.take ?_)
  refine Derivation.call (part := ts) (ts := right :: rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule ts leaving (right :: rest)
  exact statement .done

def labelled (statement : MatchNT .Statement ts) :
    MatchNT .LabelledStatement (binding :: colon :: ts) := by
  intro ρ args rest out body next
  refine Derivation.call (part := binding :: colon :: ts) (ts := rest) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl next
  refine labelC (rest := colon :: (ts ++ rest)) (.word rfl ?_)
  prefixRule ts leaving rest
  exact statement .done

def asStatement (part : MatchNT .LabelledStatement ts) : MatchNT .Statement ts := by
  intro ρ args rest out body next
  refine Derivation.call (part := ts) (ts := rest)
    (r := ⟨[],[.call .LabelledStatement [.pass .Yield,.pass .Await,.pass .Return]],.always⟩)
    (by iterate 10 apply List.Mem.tail
        exact .head _) (by simp) (part .done) rfl next

def script (statement : MatchNT .Statement ts) : Parse {} .Script [] ts := by
  refine (List.append_nil ts ▸ (?_ : Parse {} .Script [] (ts ++ [])))
  firstRule ts
  refine .take ?_
  iterate 3 firstRule ts
  exact statement .done

def target (s : MatchNT .Statement ts) := script (asStatement (labelled s))

/-- C: while (false) continue C; versus C: {while (false) continue C;}
The block interrupts the chain for continue, but not for break. -/
theorem block_interrupts :
    SourceCode.check .script {} (root (target (loop cont))) = .ok () ∧
    containsUndefinedContinueTarget (root (target (block (loop cont)))) [] [] = true ∧
    SourceCode.check .script {} (root (target (block (loop cont)))) = .error .syntaxError ∧
    SourceCode.check .script {} (root (target (block (loop jump)))) = .ok () :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem duplicate_and_missing :
    containsDuplicateLabels (root (target (asStatement (labelled jump)))) [] = true ∧
    SourceCode.check .script {} (root (target (asStatement (labelled jump)))) = .error .syntaxError ∧
    containsUndefinedBreakTarget (root (script jump)) [] = true ∧
    SourceCode.check .script {} (root (script jump)) = .error .syntaxError ∧
    SourceCode.check .script {} (root (target jump)) = .ok () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def declTokens := [binding,colon,fn,binding,lp,rp,left,brk,binding,semi,right]
def decl : Parse {} .LabelledStatement [] declTokens := by
  firstRule declTokens
  let rest := [fn,binding,lp,rp,left,brk,binding,semi,right]
  refine labelC (rest := colon :: rest) (.word rfl ?_)
  refine Derivation.call (part := rest) (ts := []) (r := ⟨[],_,.always⟩)
    (.tail _ (.head _)) (by simp) ?_ rfl .done
  firstRule rest
  refine .word rfl (bindingC (rest := [lp,rp,left,brk,binding,semi,right]) (.word rfl ?_))
  refine Derivation.call (part := []) (ts := [rp,left,brk,binding,semi,right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) .done rfl (.word rfl (.word rfl ?_))
  let js := [brk,binding,semi]
  refine Derivation.call (part := js) (ts := [right]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word rfl .done)
  prefixRule js leaving [right]
  refine .take ?_
  iterate 2 prefixRule js leaving [right]
  exact jump .done

/-- The break in C:function C(){break C;} cannot use the outer label.
In an Annex B host, the enclosing scope itself accepts the declaration. -/
theorem boundary :
    validLabelsFor {annexB := true} (root decl) = true ∧
    validStatements {annexB := true} false false (root decl) = .error .syntaxError ∧
    validLabelsFor {} (root decl) = false ∧
    validLabelsFor {annexB := true, strict := true} (root decl) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem legacy (two : Bool) :
    SourceCode.check .script {annexB := true} (root (Checks.FunctionAudit.top two)) = .ok () ∧
    validLabelsFor {} (root (Checks.FunctionAudit.top two)) = false := by
  cases two <;> exact ⟨rfl,rfl⟩

def bare : Parse {} .LabelledStatement [] [binding,colon,brk,binding,semi] :=
  labelled jump (rest := []) .done

theorem bare_execution (r : Realm) (δ : Dispatch) (h final : Heap) (out : Outcome Completion) :
    (∃ compiled, ScriptSyntax.translateBody r {} {} (root bare) = .ok (.body compiled) ∧
      Runs δ h (compiled.run r) final out) ↔ final = h ∧ out = .ok (.normal none) := by
  refine Iff.trans (Layout.execution (k := .statement) (tree := root bare) (.mk rfl) rfl
    (answer := .ok Checks.WhileAudit.jumpBody) (by rfl)) ?_
  change (∃ name s raw, Except.ok className = (Except.ok name : Syntax.Translation JSString) ∧
    true = true ∧ Except.ok Checks.WhileAudit.jumpBody = (Except.ok s : Syntax.Translation ScriptBody) ∧
    Runs δ h (evaluate s r ([] ++ [name])) final raw ∧
    out = raw.map (LoopAudit.takeLabel name)) ↔ _
  constructor
  · rintro ⟨_,_,raw,eq,_,item,ran,rfl⟩
    cases eq
    cases item
    cases ran
    exact ⟨rfl,by simp [Except.map,LoopAudit.takeLabel]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,rfl,rfl,rfl,.done,by simp [Except.map,LoopAudit.takeLabel]⟩

end Checks.LabelAudit
