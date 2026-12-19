module

public import Ecma262.Runtime.ArgumentAudit.Grammar
public import Ecma262.Runtime.Script

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArgumentAudit
open Grammar ScriptSyntax
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def translateAt (r : Realm) (opts : Options) (cfg : Config) (tree : Node)
    (path : List Nat) (tail : Bool) : Syntax.Translation Piece :=
  (tree.fold (compileNode r opts)) path cfg tail

def item (f : Element → Syntax.Expr) (elem : Element) : IR.Arg :=
  if elem.spread then .spread (f elem).code else .single (f elem).code

def Compiles (r : Realm) (opts : Options) (cfg : Config)
    (f : Element → Syntax.Expr) (args : List Element) : Prop :=
  ∀ a ∈ args, translateAt r opts cfg a.tree a.path false = .ok (.expr (f a))

variable {r : Realm} {opts : Options} {cfg : Config} {ts : Grammar.Stream}
  {ρ : Env} {path : List Nat} {x : Node} {expr : Syntax.Expr}

private theorem never (xs : List Node) (i : Nat) : Tail.child .ArgumentList xs i = false := by
  simp [Tail.child]
  split <;> rfl

private def worker (cfg : Config) (path : List Nat) (tail : Bool) (nt : NT) (xs : List Node)
    : CompilePiece × Nat → Syntax.Translation Piece
  | (g,i) => Bind.bind (g (i::path) cfg (Tail.child nt xs i && tail)) pure

/-- An arbitrary source operand may contain a call or a tagged
template. Its translation is demanded only at its own site, with
tail position disabled even when the outer invocation is in a tail. -/
theorem Layout.translate (layout : Layout tree path args)
    (ok : Compiles r opts cfg f args) (tail : Bool) :
    translateAt r opts cfg tree path tail = .ok (.part (.arguments (args.map (item f)))) := by
  induction layout generalizing tail with
  | @single _ _ _ path | @spread _ _ _ _ path _ =>
    have first := ok _ (.head _)
    dsimp only [translateAt] at first
    unfold translateAt
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail .ArgumentList _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,never,Bool.and_false,Bool.false_and,
        Ecma262.Runtime.ScriptSyntax.fold_terminal,first, *]
    rfl
  | @more _ path _ _ _ _ _ _ _ ih | @moreSpread _ path _ _ _ _ _ _ _ _ _ ih =>
    have prev := ih (fun a m => ok a (List.mem_append_left _ m)) false
    have last := ok _ (List.mem_append_right _ (.head _))
    dsimp only [translateAt] at prev last
    unfold translateAt
    rw [Node.fold,List.map_append]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail .ArgumentList _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,never,Bool.and_false,Bool.false_and,
        Ecma262.Runtime.ScriptSyntax.fold_terminal,prev,last, *]
    rfl
  | @empty _ _ _ _ path l u =>
    unfold translateAt
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Node.foldChildren,Ecma262.Runtime.ScriptSyntax.fold_terminal,Ecma262.Runtime.ScriptSyntax.fold_terminal,l,u]
    rfl
  | @parens _ _ path _ _ _ _ _ _ _ ih | @trailing _ _ path _ _ _ _ _ _ _ _ _ ih =>
    have prev := ih ok false
    unfold translateAt at prev ⊢
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail .Arguments _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Tail.no_tail_arguments,
        Bool.and_false,Bool.false_and,Ecma262.Runtime.ScriptSyntax.fold_terminal,prev, *]
    rfl

end Ecma262.Runtime.ArgumentAudit
