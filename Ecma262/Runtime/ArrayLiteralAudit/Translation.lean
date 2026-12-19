module

public import Ecma262.Runtime.ArrayLiteralAudit.Grammar
public import Ecma262.Runtime.ArgumentAudit.Translation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ArrayLiteralAudit
open Grammar ScriptSyntax LiteralObjects
open ArgumentAudit (translateAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def element (r : Realm) (f : OperandSite → Syntax.Expr) : Slot → LiteralElement
  | .holes n => .elision (n+1)
  | .single s => .single ((f s).eval r)
  | .spread s => .spread ((f s).eval r)

/-- The lowered element of a slot. -/
def elementCode (f : OperandSite → Syntax.Expr) : Slot → IR.Element
  | .holes n => .elision (n+1)
  | .single s => .single (f s).code
  | .spread s => .spread (f s).code

theorem elementCode_denote (r : Realm) (f : OperandSite → Syntax.Expr) (a : Slot) :
    (elementCode f a).denote r = element r f a := by
  cases a <;> rfl

theorem elements_denote (r : Realm) (f : OperandSite → Syntax.Expr) (xs : List Slot) :
    (xs.map (elementCode f)).map (IR.Element.denote r) = xs.map (element r f) := by
  simp only [List.map_map,Function.comp_def,elementCode_denote]

def Input (r : Realm) (opts : Options) (cfg : Config) (f : OperandSite → Syntax.Expr) :
    Slot → Prop
  | .holes _ => True
  | .single s | .spread s => translateAt r opts cfg s.tree s.path false = .ok (.expr (f s))

def Compiles (r : Realm) (opts : Options) (cfg : Config) (f : OperandSite → Syntax.Expr)
    (xs : List Slot) : Prop := ∀ a ∈ xs, Input r opts cfg f a

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat}
  {f : OperandSite → Syntax.Expr}

private def worker (cfg : Config) (path : List Nat) (tail : Bool) (nt : NT) (xs : List Node)
    : CompilePiece × Nat → Syntax.Translation Piece
  | (g,i) => Bind.bind (g (i::path) cfg (Tail.child nt xs i && tail)) pure

private theorem noTail (xs : List Node) (i : Nat) : Tail.child .ArrayLiteral xs i = false := by
  simp [Tail.child]
  split <;> rfl

theorem Elision.translate (gap : Elision node n) (path : List Nat) :
    node.fold (compileNode r opts) path cfg false = .ok (.part (.literal (.elision (n+1)))) := by
  induction gap generalizing path with
  | one comma =>
    rw [Node.fold,Node.foldChildren,Ecma262.Runtime.ScriptSyntax.fold_terminal,comma]; rfl
  | next _ comma ih =>
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path false .Elision _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Bool.false_and,Bool.and_false,
        Bool.and_false,Ecma262.Runtime.ScriptSyntax.fold_terminal,comma,ih]
    rfl

private def itemPiece (r : Realm) (f : OperandSite → Syntax.Expr) : Slot → Piece
  | .single s => .expr (f s)
  | .spread s => .part (.literal (.spread (f s).code))
  | .holes n => .part (.literal (.elision (n+1)))

private theorem Item.translate (item : Item node path a) (ok : Input r opts cfg f a) :
    node.fold (compileNode r opts) path cfg false = .ok (itemPiece r f a) := by
  cases item with
  | single => exact ok
  | spread e _ =>
    simp only [Input,translateAt] at ok
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path false .SpreadElement _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Bool.false_and,Bool.and_false,
        Ecma262.Runtime.ScriptSyntax.fold_terminal,e,ok]
    rfl

theorem Elements.translate (items : Elements node path xs) (ok : Compiles r opts cfg f xs) :
    node.fold (compileNode r opts) path cfg false =
      .ok (.part (.literal (.elements (xs.map (elementCode f))))) := by
  induction items with
  | @first _ path _ _ _ item =>
    have term := item.translate (ok _ (.head _))
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path false .ElementList _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Bool.false_and,Bool.and_false,term]
    cases item <;> rfl
  | @start _ _ _ path _ _ _ gap item =>
    have term := item.translate (ok _ (.tail _ (.head _)))
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path false .ElementList _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Bool.false_and,Bool.and_false,term,
        gap.translate]
    cases item <;> rfl
  | @more _ path _ _ _ _ _ _ _ comma item ih =>
    have prev := ih (fun a m => ok a (List.mem_append_left _ m))
    have term := item.translate (ok _ (List.mem_append_right _ (.head _)))
    rw [Node.fold,List.map_append]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path false .ElementList _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Bool.false_and,Bool.and_false,term,
        prev,Ecma262.Runtime.ScriptSyntax.fold_terminal,comma]
    cases item <;> rfl
  | @middle _ path _ _ _ _ _ _ _ _ _ comma gap item ih =>
    have prev := ih (fun a m => ok a (List.mem_append_left _ (List.mem_append_left _ m)))
    have term := item.translate (ok _ (List.mem_append_right _ (.head _)))
    rw [Node.fold,List.map_append,List.map_append]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path false .ElementList _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,Bool.false_and,Bool.and_false,term,
        prev,Ecma262.Runtime.ScriptSyntax.fold_terminal,comma,gap.translate]
    cases item <;> rfl

theorem Layout.translate (layout : Layout node path xs) (ok : Compiles r opts cfg f xs) (tail : Bool) :
    translateAt r opts cfg node path tail =
      .ok (ofPart (Syntax.result (.array (xs.map (elementCode f))))) := by
  unfold translateAt
  cases layout with
  | empty l u =>
    rw [Node.fold,Node.foldChildren,Node.foldChildren,Ecma262.Runtime.ScriptSyntax.fold_terminal,Ecma262.Runtime.ScriptSyntax.fold_terminal,l,u]; rfl
  | holes l gap u =>
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail .ArrayLiteral _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,noTail,Bool.and_false,Bool.false_and,
        Ecma262.Runtime.ScriptSyntax.fold_terminal,l,u,gap.translate]
    rfl
  | list _ items _ | trailing _ items _ _ =>
    have prev := items.translate ok
    rw [Node.fold]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail .ArrayLiteral _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,noTail,Bool.and_false,Bool.false_and,
        Ecma262.Runtime.ScriptSyntax.fold_terminal,prev, *]
    rfl
  | endGap l items comma gap u =>
    have prev := items.translate (f := f) (r := r) (opts := opts) (cfg := cfg)
      (fun a m => ok a (List.mem_append_left _ m))
    rw [Node.fold,List.map_append]
    conv =>
      lhs; whnf; pattern List.mapM _ _
      change (List.mapM (worker cfg path tail .ArrayLiteral _) _ : Syntax.Translation (List Piece))
      simp only [Node.foldChildren,List.zipIdx_cons,List.mapM_cons,worker,noTail,Bool.and_false,Bool.false_and,
        Ecma262.Runtime.ScriptSyntax.fold_terminal,prev,comma,l,u,gap.translate]
    rfl

end Ecma262.Runtime.ArrayLiteralAudit
