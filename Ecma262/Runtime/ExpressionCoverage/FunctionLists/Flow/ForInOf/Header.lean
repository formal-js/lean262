module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements
public import Ecma262.Runtime.StatementAudit.ForLoops.Enumerate

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
open Grammar SourceCode ScriptSyntax LoopAudit Declarations
open StatementAudit.ForLoops (Checked Items position project)
open ForOfAudit (Mode Lhs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {ctx : Context} {root x y : Node} {ts us vs br it : Grammar.Stream}
  {ρ σ τ φ κ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {c cfg : Config} {p : Piece} {ps : List Piece} {ss : List Slot}
  {k j nt : NT}

open StatementErrors (validLexicalNames)

def allowed : List NT := [.Expression,.AssignmentExpression,.LeftHandSideExpression,
  .AssignmentPattern,.ForBinding,.ForDeclaration,.Statement]

def validChild (stmt : Node) : Node → Bool
  | .terminal _ => true
  | node@(.production nt _ _ _) =>
    allowed.contains nt &&
      if nt == .ForDeclaration then
        match boundNames node, varDeclaredNames stmt with
        | .ok names,.ok vars => validLexicalNames names && !names.any vars.contains
        | _,_ => false
      else if nt == .Statement then !isLabelledFunction node else true
  | _ => false

/-- Check the lexical names against the body as a whole. The separate
Annex B initialized for-in alternative is restricted to sloppy scripts
and is outside this context-independent test. -/
def header (ts : Grammar.Stream) (ρ : Env) (xs : List Node) : Bool :=
  let loop := Node.production .ForInOfStatement ts ρ xs
  match StatementErrors.direct loop .Statement with
  | none => false
  | some stmt => xs.all (validChild stmt)

theorem accepted_child (pass : header us σ xs = true) :
    ∃ body, StatementErrors.direct (.production .ForInOfStatement us σ xs) .Statement = some body ∧
      ∀ x ∈ xs, validChild body x = true := by
  simp only [header] at pass
  split at pass
  · contradiction
  · exact ⟨_,by assumption,List.all_eq_true.mp pass⟩

theorem notLabelled (pass : header us σ xs = true) (mem : x ∈ xs) :
    (x.symbol == some .Statement && isLabelledFunction x) = false := by
  obtain ⟨stmt,_,each⟩ := accepted_child pass
  have yes := each x mem
  cases x with
  | terminal => rfl
  | token => contradiction
  | production nt =>
    by_cases t : nt = .Statement
    · subst nt
      simpa [validChild,allowed,Node.symbol] using yes
    · simp [Node.symbol,t]

theorem noAnnex (pass : header us σ xs = true) :
    StatementAudit.ForLoops.isAnnex xs = false := by
  obtain ⟨stmt,_,each⟩ := accepted_child pass
  apply List.any_eq_false.mpr
  intro x mem bad
  have yes := each _ mem
  cases x with
  | terminal => contradiction
  | token => contradiction
  | production nt =>
    have eq : nt = .Initializer := Option.some.inj (eq_of_beq bad)
    subst nt
    contradiction

theorem permitted (pass : header us σ xs = true) (mem : Node.production nt ts ρ ys ∈ xs) :
    nt ∈ allowed := by
  obtain ⟨stmt,_,each⟩ := accepted_child pass
  exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (each _ mem)).1

theorem legal (pass : header us σ xs = true) (mem : Node.production .ForDeclaration ts ρ ys ∈ xs)
    (bound : boundNames (.production .ForDeclaration ts ρ ys) = .ok names) :
    validLexicalNames names = true := by
  obtain ⟨stmt,_,each⟩ := accepted_child pass
  have yes := each _ mem
  cases eq : varDeclaredNames stmt <;> simp [validChild,bound,eq] at yes
  exact yes.2.1

theorem safe (pass : header us σ xs = true)
    (children : ∀ a α ys, Node.production .Statement a α ys ∈ xs →
      Jumps.Safe true (.production .Statement a α ys)) :
    Jumps.Safe true (.production .ForInOfStatement us σ xs) := by
  intro q l enabled
  have legal : Labels.illegalBody q (.production .ForInOfStatement us σ xs) = false := by
    cases q <;> first | rfl | exact List.any_eq_false.mpr (fun _ mem => Bool.eq_false_iff.mp (notLabelled pass mem))
  have sub : xs.any (fun x => Labels.inspect q x (Labels.clearPending q l)) = false := by
    apply List.any_eq_false.mpr
    intro x mem
    obtain ⟨stmt,_,each⟩ := accepted_child pass
    have yes := each _ mem
    apply Bool.eq_false_iff.mp
    cases x with
    | terminal => rfl
    | token => contradiction
    | production nt =>
      have k := permitted pass mem
      simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | skip
      exact children _ _ _ mem q _ (by cases q <;> exact enabled)
  change (if !xs.any (·.symbol == some .Initializer) && Labels.illegalBody q _ then true
    else (Node.foldChildren _ xs).any (fun f : Labels.Context → Bool => f (Labels.clearPending q l))) = false
  rw [legal,Bool.and_false,Supplemental.fold_children,List.any_map]
  exact sub

theorem checked (s : ParameterOperands.Supply ctx root)
    (v : Valid ctx (.production .ForInOfStatement us σ xs))
    (pass : header us σ xs = true) :
    Checked ctx.realm ctx.opts ctx.cfg (.production .ForInOfStatement us σ xs) := by
  have expr : validExpressionNode ctx.cfg.strict ctx.cfg.moduleGoal
      (ctx.realm.browser || ctx.opts.legacyCallTargets) (.production .ForInOfStatement us σ xs) = true := by
    have mode : StrictMode.mode ctx.cfg.strict (.production .ForInOfStatement us σ xs) = ctx.cfg.strict := by
      cases ctx.cfg.strict <;> rfl
    have yes := v.here.1
    rw [mode] at yes
    exact yes
  refine ⟨?_,expr,((Supplemental.complete_iff _).mp v.complete).1⟩
  let loop := Node.production .ForInOfStatement us σ xs
  obtain ⟨stmt,found,each⟩ := accepted_child pass
  have sym := List.find?_some found
  change (stmt.symbol == some .Statement) = true at sym
  have label := notLabelled pass (List.mem_of_find?_eq_some found)
  rw [sym,Bool.true_and] at label
  have init : StatementErrors.direct loop .Initializer = none :=
    List.find?_eq_none.mpr (List.any_eq_false.mp (noAnnex pass))
  simp only [accepted,validStatementNode,Node.symbol,StatementErrors.checkIteration,
    found,show StatementErrors.direct (.production .ForInOfStatement us σ xs) .Initializer = none from init,
    Option.isSome_none,Bool.false_eq_true,ite_false,label,s.strict,expr,ite_true]
  cases decl : StatementErrors.direct loop .ForDeclaration with
  | none => rfl
  | some child =>
    have tag := List.find?_some decl
    have hit : child.symbol = some .ForDeclaration := eq_of_beq tag
    have good := each _ (List.mem_of_find?_eq_some decl)
    cases child with
    | terminal | token => contradiction
    | production nt span env cs =>
      cases hit
      cases e : boundNames (.production .ForDeclaration span env cs) <;>
        cases f : varDeclaredNames stmt <;> simp [validChild,e,f] at good
      rename_i names vars
      have clear : names.any vars.contains = false := by simpa using good.2.2
      simp only [e,Bind.bind,Except.bind,good.2.1,clear,ite_true,Bool.false_eq_true,ite_false]
      rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.ForInOf
