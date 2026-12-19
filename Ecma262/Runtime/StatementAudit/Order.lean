module

public import Ecma262.Runtime.StatementAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar ScriptSyntax LoopAudit Syntax

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def decode : Translation Piece → Translation ScriptBody
  | .ok (.body body) => .ok body
  | .ok _ => .error (.unsupported (some .StatementList))
  | .error gap => .error gap

def read (r : Realm) (opts : Options) (cfg : Config) (s : Site) :=
  decode (compile r opts s.tree s.path cfg s.tail)

variable {c cfg : Config} {r : Realm} {opts : Options} {path : List Nat}
    {tail : Bool} {sites : List Site} {x prev : Node}
    {ts us : Grammar.Stream} {ρ σ : Env}

private theorem first_item (r : Realm) (opts : Options) (cfg : Config) :
    compile r opts (.production .StatementList ts ρ [x]) path cfg tail =
      (decode (compile r opts x (0::path) cfg tail)).map (fun a => Piece.items [a]) := by
  have p : pieces r opts .StatementList [x] path cfg tail =
      (compile r opts x (0::path) cfg tail).map (fun p => [p]) := by
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,compile]
    have pos : (Tail.child .StatementList [x] 0 && tail) = tail := by cases tail <;> rfl
    rw [pos]
    cases Node.fold (compileNode r opts) x (0::path) cfg tail <;> rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .StatementList [x] path cfg tail
    rw [p]
  cases compile r opts x (0::path) cfg tail with
  | error => rfl
  | ok piece => cases piece <;> rfl

def extend (before : Translation (List ScriptBody)) (last : Translation ScriptBody) :
    Translation (List ScriptBody) := do
  let xs ← before
  let x ← last
  return xs ++ [x]

private theorem more_items {before : Translation (List ScriptBody)}
    (prior : compile r opts prev (0::path) cfg tail = before.map Piece.items) :
    compile r opts (.production .StatementList ts ρ [prev,x]) path cfg tail =
      (extend before (decode (compile r opts x (1::path) cfg
        (tail && !Tail.containsUsing prev)))).map Piece.items := by
  have p : pieces r opts .StatementList [prev,x] path cfg tail = (do
      let xs ← before
      let b ← compile r opts x (1::path) cfg (tail && !Tail.containsUsing prev)
      return [.items xs,b]) := by
    unfold compile at prior
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,compile]
    have a : (Tail.child .StatementList [prev,x] 0 && tail) = tail := by cases tail <;> rfl
    have b : Tail.child .StatementList [prev,x] (0+1) = !Tail.containsUsing prev := rfl
    rw [a,b,Bool.and_comm (!Tail.containsUsing prev),prior]
    generalize Node.fold (compileNode r opts) x _ _ _ = ans
    cases before <;> cases ans <;> rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .StatementList [prev,x] path cfg tail
    rw [p]
  generalize compile _ _ _ _ _ _ = ans
  cases before with
  | error => rfl
  | ok items =>
    cases ans with
    | error => rfl
    | ok piece => cases piece <;> rfl

theorem Order.value (form : Order c x path tail sites) (r : Realm) (opts : Options) (cfg : Config) :
    compile r opts x path cfg tail = (sites.mapM (read r opts cfg)).map Piece.items := by
  induction form with
  | first item =>
    rw [first_item,item.compile_eq]
    simp only [List.mapM_cons,List.mapM_nil,read]
    generalize decode _ = ans
    cases ans <;> rfl
  | @more prev path tail sites x s ts ρ prior item ih =>
    rw [more_items ih,item.compile_eq,List.mapM_append]
    change (extend _ (read r opts cfg s)).map _ = _
    simp only [List.mapM_cons,List.mapM_nil]
    cases sites.mapM (read r opts cfg) <;> cases read r opts cfg s <;> rfl

end Ecma262.Runtime.StatementAudit
