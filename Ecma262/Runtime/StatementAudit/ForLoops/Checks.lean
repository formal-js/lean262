module

public import Ecma262.Runtime.StatementAudit.ForLoops.Ready

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

open StatementErrors AnnexC StrictMode Declarations

structure Checked (r : Realm) (opts : Options) (cfg : Config) (node : Node) : Prop where
  valid : accepted r opts cfg node = .ok ()
  expr : validExpressionNode cfg.strict cfg.moduleGoal (r.browser || opts.legacyCallTargets) node = true
  closed : Supplemental.request node = none

private theorem completed {path : List Nat} {n : Node}
    (whole : fullyRefined n) (found : occurrence n path = some x) : fullyRefined x := by
  induction path generalizing n with
  | nil => cases found;exact whole
  | cons i path ih =>
    cases e : n.children[i]? <;> simp [occurrence,e] at found
    exact ih ((Supplemental.complete_iff _).mp whole |>.2 _ (List.mem_of_getElem? e)) found

theorem checked (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Request r n y s k) (kind : k = .ForStatement ∨ k = .ForInOfStatement) :
    Checked r opts (config r (base r) n) s.tree := by
  have m := req.strict (by rcases kind with rfl|rfl <;> decide)
  refine ⟨?_,?_,((Supplemental.complete_iff _).mp (completed ok.parsed.complete req.occurrence)).1⟩
  · have localOk := (local_checked ok req.occurrence m).1
    simpa [accepted,base,config,Entry.config,Entry.goal,sourceFeatures,
      show (NT.Script == NT.Module) = false from rfl] using localOk
  have passes := ok.errors
  unfold check checkMode at passes
  have checked := ((sequence_ok _ _).mp passes).1
  have complete := ok.parsed.complete
  have stable := Supplemental.normalize_complete complete
  unfold checkTreeMode at checked
  simp only [stable,complete,ite_true,sequence_ok] at checked
  have expr := checked.1
  unfold ExpressionErrors.check at expr
  simp only [stable,complete,ite_true] at expr
  have inherit : (Entry.script.origin.initial n || (Entry.script.config (sourceFeatures r opts)).moduleGoal ||
      hasUseStrictDirective n) = scriptIsStrict n := by
    simp [scriptIsStrict,Entry.origin,Entry.config,Entry.goal,StrictOrigin.initial]
  have here := checked_at (strict := scriptIsStrict n) expr req.occurrence
  rw [inherit] at here
  have h := here m
  split at h
  · assumption
  · contradiction

theorem Checked.lexical (h : Checked r opts cfg (.production .ForStatement ts ρ xs))
    (stmt : direct (.production .ForStatement ts ρ xs) .Statement = some x)
    (decl : direct (.production .ForStatement ts ρ xs) .LexicalDeclaration = some y)
    (no : direct (.production .ForStatement ts ρ xs) .Initializer = none)
    (head : boundNames y = .ok names) (body : varDeclaredNames x = .ok vars) :
    names.any vars.contains = false := by
  have ok := h.valid
  apply Bool.eq_false_iff.mpr
  intro clash
  simp only [accepted,validStatementNode,Node.symbol,checkIteration,stmt,no,
    Option.isSome_none,Bool.false_eq_true,ite_false,decl] at ok
  cases labelled : isLabelledFunction x <;> rw [labelled] at ok <;> try contradiction
  cases test : checkLexical y with
  | error => rw [test] at ok;contradiction
  | ok v =>
    rw [test,head,body] at ok
    simp only [Bind.bind,Except.bind,clash,ite_true] at ok
    contradiction

theorem Checked.declaration (h : Checked r opts cfg (.production .ForInOfStatement ts ρ xs))
    (stmt : direct (.production .ForInOfStatement ts ρ xs) .Statement = some x)
    (decl : direct (.production .ForInOfStatement ts ρ xs) .ForDeclaration = some y)
    (no : direct (.production .ForInOfStatement ts ρ xs) .Initializer = none)
    (head : boundNames y = .ok names) (body : varDeclaredNames x = .ok vars) :
    names.any vars.contains = false := by
  have ok := h.valid
  apply Bool.eq_false_iff.mpr
  intro clash
  simp only [accepted,validStatementNode,Node.symbol,checkIteration,stmt,no,
    Option.isSome_none,Bool.false_eq_true,ite_false,decl] at ok
  cases labelled : isLabelledFunction x <;> rw [labelled] at ok <;> try contradiction
  rw [head,body] at ok
  cases valid : validLexicalNames names <;>
    simp only [Bind.bind,Except.bind,clash,ite_true,valid,Bool.false_eq_true,ite_false] at ok <;>
    contradiction

theorem Checked.annex (h : Checked r opts cfg (.production .ForInOfStatement ts ρ xs))
    (stmt : direct (.production .ForInOfStatement ts ρ xs) .Statement = some x)
    (init : direct (.production .ForInOfStatement ts ρ xs) .Initializer = some y) :
    (cfg.strict || cfg.moduleGoal || !(cfg.annexB || r.browser)) = false := by
  have ok := h.valid
  simp only [accepted,validStatementNode,Node.symbol,checkIteration,stmt,init,
    Option.isSome_some,ite_true,checkForInInitializer] at ok
  split at ok
  · split at ok
    · rename_i guard
      simp at guard
      rcases guard with ⟨⟨a|a,b⟩,d⟩ <;> simp [a,b,d]
    · contradiction
  · contradiction

theorem Checked.reference {z : Syntax.Expr}
    (h : Checked r opts cfg (.production .ForInOfStatement ts ρ xs))
    (child : x ∈ xs) (lhs : x.symbol = some .LeftHandSideExpression)
    (actual : isDestructuring x = false)
    (target : z.target = CallAudit.targetOf
        (assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) x)) :
    (z.target == .invalid) = false := by
  have ok := h.expr
  rw [validExpressionNode] at ok
  have yes := List.all_eq_true.mp ok _ child
  simp only [lhs,actual,bne_self_eq_false,Bool.false_or,Bool.or_false] at yes
  rw [target]
  cases e : assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets) x <;>
    rw [e] at yes <;> first | rfl | contradiction

theorem fromBody (names : varDeclaredNames x = .ok vs) :
    ∃ sc, scopes x = .ok sc ∧ namesOf sc.normal.variables = .ok vs := by
  unfold varDeclaredNames at names
  cases e : scopes x with
  | error => rw [e] at names;contradiction
  | ok sc => rw [e] at names;exact ⟨sc,rfl,names⟩

theorem one (a : boundNames x = .ok ns) : namesOf [x] = .ok ns := by
  simp only [namesOf,List.mapM_cons,a,List.mapM_nil,Bind.bind,Except.bind,pure,Except.pure,
    List.flatten_cons,List.flatten_nil,List.append_nil]

end Ecma262.Runtime.StatementAudit.ForLoops
