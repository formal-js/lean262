module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Arms

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
open Grammar ScriptSyntax LoopAudit Declarations
open TryAudit (Arms)
open StatementAudit (names_append)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {x y z target : Node} {r : Realm} {opts : Options} {cfg : Config} {kw : Stream}
    {path : List Nat} {tail allow : Bool} {p q f : ScriptBody}
    {locals : List JSString} {param : Option IR.CatchParam}

theorem pair (a : Facts allow x p) (b : Facts allow y q)
    (eq : scopes target = only (only (both (scopes x) (scopes y)))) (run : IR.Stmt) :
    Exports allow target ((ScriptBody.list [p,q]).nested run) := by
  obtain ⟨u,su,nu⟩ := a.source
  obtain ⟨v,sv,nv⟩ := b.source
  refine ⟨⟨u.normal.variables ++ v.normal.variables,?_,?_⟩,rfl,rfl,rfl,?_,fun off => ?_⟩
  · rw [eq,su,sv]; rfl
  · simpa [ScriptBody.list,ScriptBody.nested] using names_append nu nv
  · have left := a.vars
    have right := b.vars
    unfold blockVars at *
    simp only [ScriptBody.list,ScriptBody.nested,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.filter_append,left,right]
  · obtain ⟨l,c⟩ := a.clear off
    obtain ⟨l',c'⟩ := b.clear off
    simp [ScriptBody.list,ScriptBody.nested,l,c,l',c']

theorem triple (a : Facts allow x p) (b : Facts allow y q) (c : Facts allow z f)
    (eq : scopes target = only (only (both (both (scopes x) (scopes y)) (scopes z)))) (run : IR.Stmt) :
    Exports allow target ((ScriptBody.list [p,q,f]).nested run) := by
  obtain ⟨u,su,nu⟩ := a.source
  obtain ⟨v,sv,nv⟩ := b.source
  obtain ⟨w,sw,nw⟩ := c.source
  refine ⟨⟨u.normal.variables ++ v.normal.variables ++ w.normal.variables,?_,?_⟩,rfl,rfl,rfl,?_,fun off => ?_⟩
  · rw [eq,su,sv,sw]; rfl
  · simpa [ScriptBody.list,ScriptBody.nested] using names_append (names_append nu nv) nw
  · have left := a.vars
    have mid := b.vars
    have right := c.vars
    unfold blockVars at *
    simp only [ScriptBody.list,ScriptBody.nested,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.filter_append,left,mid,right]
  · obtain ⟨l,g⟩ := a.clear off
    obtain ⟨m,d⟩ := b.clear off
    obtain ⟨l',g'⟩ := c.clear off
    simp [ScriptBody.list,ScriptBody.nested,l,m,g,d,l',g']

theorem pair_parts (word : spelling kw = [116,114,121])
    (first : compile r opts x (1::path) cfg false = .ok (.block p locals))
    (last : compile r opts y (2::path) cfg tail = .ok piece) :
    pieces r opts .TryStatement [.terminal kw,x,y] path cfg tail =
      .ok [.word [116,114,121],.block p locals,piece] := by
  have a : Tail.child .TryStatement [.terminal kw,x,y] 1 = false := rfl
  have b : Tail.child .TryStatement [.terminal kw,x,y] 2 = true := rfl
  unfold compile at first last
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    Nat.reduceAdd,a,b,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,first,last,terminal,word]
  rfl

theorem triple_parts (word : spelling kw = [116,114,121])
    (first : compile r opts x (1::path) cfg false = .ok (.block p locals))
    (mid : compile r opts y (2::path) cfg false = .ok (.handler q param))
    (last : compile r opts z (3::path) cfg tail = .ok (.cleanup f)) :
    pieces r opts .TryStatement [.terminal kw,x,y,z] path cfg tail =
      .ok ((Arms.both q param f).parts p locals) := by
  obtain ⟨a,b,c⟩ := Tail.tail_finally (.terminal kw) x y z
  unfold compile at first mid last
  simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
    Nat.reduceAdd,a,b,c,Bool.and_false,Bool.false_and,Bool.and_true,Bool.true_and,first,mid,last,terminal,word]
  rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
