module

public import Ecma262.Runtime.ExpressionCoverage.Functions.Binding
public import Ecma262.Runtime.ExpressionCoverage.Context
public import Ecma262.Runtime.StatementAudit.Targets
public import Ecma262.Runtime.FunctionDefinitionAudit.Static
public import Ecma262.Runtime.LoopAudit.Compiler
public import Ecma262.Runtime.LabelAudit.Long

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Functions.Oversized
open Grammar Grammar.JSONScript ParameterAudit FunctionDefinitionAudit
open LabelAudit.Long (name build letters suffix env decoded width)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def kw : Token := ⟨[102,117,110,99,116,105,111,110],false,[]⟩
def lp : Token := ⟨[40],false,[]⟩
def rp : Token := ⟨[41],false,[]⟩
def lb : Token := ⟨[123],false,[]⟩
def rb : Token := ⟨[125],false,[]⟩
def tokens (n : Nat) := [kw,name n,lp,rp,lb,rb]
def binder (n : Nat) : Frame := ⟨[name n],env,[
    .production .Identifier [name n] env [.token .IdentifierName (name n) [root ((build n).parse [])]] ]⟩
def fn (n : Nat) : Definition .expression :=
  ⟨tokens n,env,[],kw,some (binder n),lp,⟨[],env,[]⟩,rp,lb,
    ⟨[],env,[.production .FunctionStatementList [] env []]⟩,rb⟩

def parse (n : Nat) (large : 10 < n+1) : Parse {} .FunctionExpression [] (tokens n) := by
  refine Derivation.call (part := tokens n) (ts := []) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (.word (t := kw) rfl (.take ?_)) rfl .done
  refine Derivation.call (part := [name n]) (ts := [lp,rp,lb,rb]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl (.word (t := lp) rfl ?_)
  · refine Derivation.call (part := [name n]) (ts := [lp,rp,lb,rb])
      (r := ⟨[],_,.exclude ReservedWord⟩) (.head _) (by simp)
      (.token (Build.lexical ((build n).parse []) _) .done) ?_ .done
    have ok := (IdentifierReference.not_reserved ((name n).text.map Fin.val)
      (by simpa [name,letters,suffix])).1
    simp [Condition.holds,spelling,ok]
  · refine Derivation.call (part := []) (ts := [rp,lb,rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) .done rfl (.word (t := rp) rfl (.word (t := lb) rfl ?_))
    refine Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) ?_ rfl (.word (t := rb) rfl .done)
    exact Derivation.call (part := []) (ts := [rb]) (r := ⟨[],_,.always⟩)
      (.head _) (by simp) (.skip .done) rfl .done

theorem parse_tree (n : Nat) (large : 10 < n+1) : root (parse n large) = (fn n).node := by
  have h := Build.lexical_forest ((build n).parse []) env
  change Node.production .FunctionExpression _ _
    [_,.production .BindingIdentifier _ _ [.production .Identifier _ _
      [.token .IdentifierName _ (Build.lexical ((build n).parse []) env).forest]],_,_,_,_,_,_] = _
  rw [h]
  have off : bindArgs {} env [.off .Yield,.off .Await] = env := by funext p; cases p <;> rfl
  have pass : bindArgs {} env [.pass .Yield,.pass .Await] = env := by funext p; cases p <;> rfl
  have closed : ∀ q, bindArgs {} q [] = env := fun _ => rfl
  simp only [Derivation.forest,closed,off,pass]
  rfl

theorem valid (n : Nat) (large : 10 < n+1) (cfg : Config) : (fn n).nameOK cfg = true := by
  have len : 10 < ((letters n).map Fin.val).length := by simpa [letters,suffix]
  obtain ⟨ok,strictOk⟩ := IdentifierReference.not_reserved _ len
  have short (s : List Nat) (h : s.length ≤ 10) : (List.map Fin.val (letters n) == s) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro same
    rw [same] at len
    omega
  have read : identifierCodePoints ((binder n).node .BindingIdentifier) = some (letters n) := decoded n
  change validIdentifier ((fn n).inner cfg).strict cfg.moduleGoal ((binder n).node .BindingIdentifier) = true
  unfold binder Frame.node at read ⊢
  simp [validIdentifier,read,ok,strictOk,short _ (by decide : [121,105,101,108,100].length ≤ 10),
    short _ (by decide : [97,119,97,105,116].length ≤ 10),
    short _ (by decide : [97,114,103,117,109,101,110,116,115].length ≤ 10),
    short _ (by decide : [101,118,97,108].length ≤ 10)]

theorem unavailable (n : Nat) (large : 2^53 ≤ n+1) :
    identifierStringValue ((binder n).node .BindingIdentifier) = none :=
  LabelAudit.Long.overflow n large

theorem gap (n : Nat) (large : 2^53 ≤ n+1) (r : Realm) (opts : ScriptSyntax.Options)
    (cfg : Config) (path : List Nat) (tail : Bool) :
    let x := root (parse n (by omega))
    SourceCode.checkFunction cfg x = .ok () ∧
      LoopAudit.compile r opts x path cfg tail = .error .stringLimit := by
  dsimp only
  rw [parse_tree]
  have h := valid n (by omega) cfg
  constructor
  · rw [check_function,Definition.early,h]
    cases cfg.strict <;> rfl
  · rw [LoopAudit.compile,FunctionDefinitionAudit.compile,binding_value (f := binder n) rfl h,
      unavailable n large]
    rfl

private def step (cfg : Config) (web outer : Bool) (x : Node) : ModuleResult Unit := do
  unless validExpressionNode outer cfg.moduleGoal web x do throw .syntaxError
  ExpressionErrors.checkPrimary outer cfg.moduleGoal false x

private def visit (cfg : Config) (web : Bool) (x : Node)
    (below : List (Bool → Bool → ModuleResult Unit)) (outer pending : Bool) : ModuleResult Unit := do
  let strict := StrictMode.mode outer x
  step cfg web strict x
  for (child, walk) in x.children.zip below do
    walk (strict || StrictMode.childStrict pending x child)
      (if strict then false else StrictMode.pendingArrow x child)

theorem complete (n : Nat) : fullyRefined (fn n).node = true := by
  have done : fullyRefined (root ((build n).parse [])) = true := by
    rw [Build.root_parse]
    exact (LabelAudit.Long.lexeme _ _ _).2
  let one := fun (x : Bool) => true && (x && true)
  change (true && (true && (one (one (one (fullyRefined (root ((build n).parse []))))) && true))) = true
  rw [done]
  rfl

theorem bindingLimit (n : Nat) (large : 2^53 ≤ n+1) (cfg : Config) (web outer pending : Bool) :
    ((binder n).node .BindingIdentifier).fold (visit cfg web) outer pending = .error .stringLimit := by
  let id := (binder n).node .BindingIdentifier
  let strict := StrictMode.mode outer id
  have missing : step cfg web strict id = .error .stringLimit := by
    have pass : validIdentifier strict cfg.moduleGoal id = true :=
      by
        have v := valid n (by omega) {cfg with strict}
        change validIdentifier (false || strict) cfg.moduleGoal id = true at v
        rwa [Bool.false_or] at v
    have limit : identifierStringValue id = none := unavailable n large
    change (do
      unless validIdentifier strict cfg.moduleGoal id do throw .syntaxError
      unless (identifierStringValue id).isSome do throw .stringLimit : ModuleResult Unit) = _
    rw [pass,limit]
    rfl
  unfold Frame.node; rw [Node.fold,visit]
  change (do
    step cfg web strict id
    for (child, walk) in id.children.zip (Node.foldChildren (visit cfg web) id.children) do
      walk (strict || StrictMode.childStrict pending id child)
        (if strict then false else StrictMode.pendingArrow id child) : ModuleResult Unit) = _
  rw [missing]
  rfl

theorem checked (n : Nat) (large : 2^53 ≤ n+1) (cfg : Config) (web : Bool) :
    validExpressions cfg web (root (parse n (by omega))) = .error .stringLimit := by
  rw [parse_tree]
  have fail (outer : Bool) : (fn n).node.fold (visit cfg web) outer false = .error .stringLimit := by
    unfold Definition.node; rw [Node.fold,visit]
    simp only [Definition.children,fn,Kind.async,Node.children,Bool.false_eq_true,
      ite_false,List.nil_append,List.cons_append,Option.toList,List.map_cons,List.map_nil,
      Node.foldChildren,List.zip_cons_cons,List.forIn_cons,bindingLimit n large]
    rfl
  simp only [validExpressions,ExpressionErrors.check,Supplemental.normalize_complete (complete n),
    complete,ite_true]
  exact fail _


/-- No enclosing accepted source unit can contain this expression at
any address, even in sloppy code or a branch which is never evaluated. -/
theorem excluded (n : Nat) (large : 2^53 ≤ n+1)
    (ok : SourceCode.Accepted entry features src x) (address : List Nat) :
    AnnexC.occurrence x address ≠ some (root (parse n (by omega))) := by
  rw [parse_tree]
  intro found
  have binderAt : AnnexC.occurrence (fn n).node [1] = some ((binder n).node .BindingIdentifier) := rfl
  obtain ⟨_,_,primary⟩ := StatementAudit.primary_at (CheckedTree.of_accepted ok) (occurrence_append found binderAt)
  obtain ⟨_,_,read⟩ := bindingChecks primary
  have neq := (unavailable n large).symm.trans read
  contradiction

end Ecma262.Runtime.ExpressionCoverage.Functions.Oversized
