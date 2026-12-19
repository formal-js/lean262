module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements
public import Ecma262.Runtime.ExpressionCoverage.StaticSeries.Resources.Declarations

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
open Grammar ScriptSyntax LoopAudit StatementErrors

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {x : Node} {ts us : Grammar.Stream} {ρ σ : Env} {xs ys : List Node}

def resource : List Node → Bool
  | [.production k _ _ [head,.production .BindingList ..,.terminal _]] =>
      StaticSeries.Resources.head k head
  | _ => false

/-- Only declarations, expressions and terminals can occur outside the
body of a classic loop. Resource declarations retain either using or
the refined await using head. -/
def child : Node → Bool
  | .terminal _ => true
  | .production .Expression .. | .production .VariableDeclarationList .. => true
  | x@(.production .LexicalDeclaration _ _ xs) => !containsUsing x || resource xs
  | x@(.production .Statement ..) => !isLabelledFunction x
  | _ => false

/-- The local early error includes the intersection test between
lexical header bindings and the body's VarDeclaredNames. -/
def header (ts : Grammar.Stream) (ρ : Env) (xs : List Node) : Bool :=
  xs.all child && (checkIteration {} false (.production .ForStatement ts ρ xs)).isOk

private theorem body_clear (ok : child x = true) :
    (x.symbol == some .Statement && isLabelledFunction x) = false := by
  unfold child at ok
  split at ok <;> first | rfl | contradiction | exact (Bool.not_eq_true' _).mp ok

private theorem individual (yes : child x = true)
    (body : ∀ us σ ys, x = .production .Statement us σ ys →
      Jumps.Safe true (.production .Statement us σ ys)) :
    Jumps.Safe true x := by
  unfold child at yes
  split at yes <;> first | contradiction | exact fun _ _ _ => rfl | exact body _ _ _ rfl

theorem safe (pass : header ts ρ xs = true)
    (children : ∀ a α ys, Node.production .Statement a α ys ∈ xs →
      Jumps.Safe true (.production .Statement a α ys)) :
    Jumps.Safe true (.production .ForStatement ts ρ xs) := by
  intro q l enabled
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1
  have next : true = true → (Labels.clearPending q l).inIteration = true := by
    cases q <;> exact enabled
  have clear : Labels.illegalBody q (.production .ForStatement ts ρ xs) = false := by
    cases q <;> try rfl
    exact List.any_eq_false.mpr (fun y m => Bool.eq_false_iff.mp (body_clear (all y m)))
  have below : (xs.map (Labels.inspect q)).any (· (Labels.clearPending q l)) = false := by
    rw [List.any_map]
    apply List.any_eq_false.mpr
    intro x m
    apply Bool.eq_false_iff.mp
    exact individual (all x m) (fun a α ys eq => children a α ys (eq ▸ m)) q _ next
  unfold Labels.inspect
  rw [Node.fold,Supplemental.fold_children]
  change (if Labels.illegalBody q _ then true else
    (xs.map (Labels.inspect q)).any (· (Labels.clearPending q l))) = false
  rw [clear,below];rfl

theorem checked (pass : header ts ρ xs = true) (r : Realm) (opts : Options) (cfg : Config) :
    accepted r opts cfg (.production .ForStatement ts ρ xs) = .ok () := by
  obtain ⟨all,test⟩ := Bool.and_eq_true_iff.mp pass
  have none : StatementErrors.direct (.production .ForStatement ts ρ xs) .Initializer = Option.none := by
    unfold StatementErrors.direct
    apply List.find?_eq_none.mpr

    intro x mem
    have h := List.all_eq_true.mp all x mem
    unfold child at h
    split at h <;> first | exact Bool.eq_false_iff.mp rfl | contradiction
  change checkIteration {cfg with annexB := cfg.annexB || r.browser} (r.browser || opts.legacyCallTargets) (.production .ForStatement ts ρ xs) = _
  have base : checkIteration {} false (.production .ForStatement ts ρ xs) = .ok () := by
    cases eq : checkIteration {} false (.production .ForStatement ts ρ xs) with
    | ok u => cases u; rfl
    | error => rw [eq] at test; contradiction
  simpa only [checkIteration,none,Option.isSome_none,Bool.false_eq_true,ite_false,Node.symbol]
    using base

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Classic
