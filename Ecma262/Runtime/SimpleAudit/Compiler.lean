module

public import Ecma262.Runtime.SimpleAudit.Labels
public import Ecma262.Runtime.SimpleAudit.Return
public import Ecma262.Runtime.LabelAudit.Identifier

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SimpleAudit
open Grammar ScriptSyntax
open LoopAudit (compile pieces)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A hypothesis only for the immediate expression child. A return
passes the incoming tail flag at index one. An expression statement
always passes false at index zero. Labels are compiled below. -/
inductive Children (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) (tail : Bool) :
    Goal → Option Node → Code → Prop
  | empty : Children r opts cfg path tail .empty none .empty
  | debugger : Children r opts cfg path tail .debugger none .debugger
  | expression (ok : compile r opts node (0::path) cfg false = .ok (.expr e)) :
      Children r opts cfg path tail .expression (some node) (.expression e)
  | short (cont : Bool) :
      Children r opts cfg path tail (.exit (jumpExit cont)) none (.jump cont none)
  | jump (cont : Bool)
      (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal node = true)
      (value : identifierStringValue node = some n) :
      Children r opts cfg path tail (.exit (jumpExit cont)) (some node) (.jump cont (some n))
  | bareReturn : Children r opts cfg path tail (.exit .ret) none (.returning none)
  | valued (ok : compile r opts node (1::path) cfg tail = .ok (.expr e)) :
      Children r opts cfg path tail (.exit .ret) (some node) (.returning (some e))

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {goal : Goal} {tree arg : Node} {child : Option Node} {code : Code} {ρ : Env}
    {ts w z : Grammar.Stream} {ns : List Node} {e : Syntax.Expr} {n : JSString}
    {cont : Bool} {ps : List Piece}

theorem return_tail (tag : arg.symbol = some .Expression) :
    Tail.child .ReturnStatement [.terminal w,arg,.terminal z] 1 = true := by
  simp [Tail.child,tag]

theorem expression_tail (arg : Node) :
    Tail.child .ExpressionStatement [arg,.terminal z] 0 = false := rfl

private theorem terminal (w : Grammar.Stream) :
    Node.fold (compileNode r opts) (.terminal w) path cfg tail = .ok (.word (spelling w)) := by
  rw [Node.fold]
  rfl

private theorem compile_return
    (parts : pieces r opts .ReturnStatement ns path cfg tail =
      .ok [.word Exit.ret.word,.expr e,.word [59]]) :
    compile r opts (.production .ReturnStatement ts ρ ns) path cfg tail =
      .ok (.body ((Code.returning (some e)).program ρ)) := by
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [parts]
  cases mode : ρ .Yield && ρ .Await <;>
    simp only [assemble,show NodeKind.of .ReturnStatement = .returnStatement from rfl,
      Code.program,asyncMode,mode,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private theorem compile_expression
    (parts : pieces r opts .ExpressionStatement ns path cfg tail = .ok [.expr e,.word [59]]) :
    compile r opts (.production .ExpressionStatement ts ρ ns) path cfg tail =
      .ok (.body ((Code.expression e).program ρ)) := by
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts _ ns path cfg tail
    rw [parts]
  rfl

private theorem compile_label
    (parts : pieces r opts (jumpExit cont).goal ns path cfg tail =
      .ok [.word (jumpExit cont).word,.name n,.word [59]]) :
    compile r opts (.production (jumpExit cont).goal ts ρ ns) path cfg tail =
      .ok (.body ((Code.jump cont (some n)).program ρ)) := by
  cases cont
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
      change pieces r opts _ ns path cfg tail
      rw [parts]
    rfl

private theorem parts_value
    (kw : spelling w = Exit.ret.word) (tag : arg.symbol = some .Expression) (semi : spelling z = [59])
    (ok : compile r opts arg (1::path) cfg tail = .ok (.expr e)) :
    pieces r opts .ReturnStatement [.terminal w,arg,.terminal z] path cfg tail =
      .ok [.word Exit.ret.word,.expr e,.word [59]] := by
  unfold compile at ok
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil]
  have f := return_tail (w := w) (z := z) tag
  simp only [f,Bool.and_true,Bool.true_and,ok]
  erw [terminal,terminal,kw,semi]
  rfl

private theorem parts_expression
    (semi : spelling z = [59]) (ok : compile r opts arg (0::path) cfg false = .ok (.expr e)) :
    pieces r opts .ExpressionStatement [arg,.terminal z] path cfg tail = .ok [.expr e,.word [59]] := by
  unfold compile at ok
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    expression_tail,Bool.and_false,Bool.false_and,ok]
  erw [terminal,semi]
  rfl

private theorem parts_label
    (kw : spelling w = (jumpExit cont).word)
    (tag : arg.symbol = some .LabelIdentifier) (semi : spelling z = [59])
    (valid : validIdentifier (cfg.strict || cfg.moduleGoal) cfg.moduleGoal arg = true)
    (value : identifierStringValue arg = some n) :
    pieces r opts (jumpExit cont).goal [.terminal w,arg,.terminal z] path cfg tail =
      .ok [.word (jumpExit cont).word,.name n,.word [59]] := by
  have c (path : List Nat) (tail : Bool) := LabelAudit.identifier arg tag r opts cfg path tail
  unfold compile at c
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    c,valid,ite_true,value]
  erw [terminal,terminal,kw,semi]
  cases cont <;> rfl

theorem translated (layout : Layout goal ρ tree child)
    (inputs : Children r opts cfg path tail goal child code) :
    compile r opts tree path cfg tail = .ok (.body (code.program ρ)) := by
  cases inputs with
  | empty =>
    cases layout
    unfold compile
    rw [Node.fold]
    rfl
  | debugger =>
    cases layout
    unfold compile
    rw [Node.fold]
    rfl
  | bareReturn =>
    cases layout
    unfold compile
    rw [Node.fold]
    conv => lhs; delta compileNode; whnf
    cases mode : ρ .Yield && ρ .Await <;> rfl
  | short cont =>
    cases layout
    cases cont <;> unfold compile <;> rw [Node.fold] <;> rfl
  | expression ok =>
    cases layout with
    | expression _ semi => exact compile_expression (parts_expression semi ok)
  | valued ok =>
    cases layout with
    | long _ kw tag semi => exact compile_return (parts_value kw tag semi ok)
  | jump cont valid value =>
    rename_i node name
    cases layout with
    | long _ kw tag semi =>
      have label : node.symbol = some .LabelIdentifier := by
        cases cont <;> exact tag
      exact compile_label (parts_label kw label semi valid value)

end Ecma262.Runtime.SimpleAudit
