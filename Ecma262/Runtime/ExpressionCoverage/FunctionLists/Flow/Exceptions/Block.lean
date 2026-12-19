module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Permits
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions.Labels
public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Statements
public import Ecma262.Runtime.StatementAudit.Exceptions.Sites

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
open Grammar ScriptSyntax LoopAudit Declarations
open StatementAudit.Blocks (Normal lex vars result legacy)
open StaticSeries (Site)

variable {dup : Bool}
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {root x y : Node} {k : NT} {ts : Stream} {ρ : Env} {xs : List Node}
    {path : List Nat} {tail allow : Bool} {p : ScriptBody}

def Children (ctx : Context) (root : Node) (allow : Bool) (ls : List Node) :=
  ∀ y ∈ ls, Within root y → Valid ctx y → ∀ path tail, ∃ ps, Blocks.Rows ctx y path tail ps allow

theorem down (site : Site ctx root (.production k ts ρ xs))
    (kind : k ∈ [.Statement,.TryStatement,.Catch,.CatchParameter,.Block,.Finally])
    (mem : y ∈ xs) : Site ctx root y := by
  refine ⟨site.supply,(site.here.child mem).position,site.valid.child mem ?_⟩
  intro rest
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl|rfl|rfl <;> cases ctx.cfg.strict <;> cases y <;> rfl

structure Facts (allow : Bool) (x : Node) (p : ScriptBody) : Prop where
  source : ∃ sc, scopes x = .ok sc ∧ namesOf sc.normal.variables = .ok (p.variables.flatMap IR.VarDecl.names)
  vars : blockVars p = p.variables
  clear : allow = false → p.freeBreak = false ∧ p.freeContinue = false

theorem Facts.wrap (h : Facts allow x p) (eq : scopes y = only (scopes x)) : Facts allow y p := by
  obtain ⟨sc,source,names⟩ := h.source
  refine ⟨⟨.same sc.normal.onlyVars,?_,names⟩,h.vars,h.clear⟩
  rw [eq,source];rfl

theorem Facts.names (h : Facts allow x p) :
    varDeclaredNames x = .ok (p.variables.flatMap IR.VarDecl.names) := by
  obtain ⟨_,eq,ns⟩ := h.source
  unfold varDeclaredNames
  rw [eq];exact ns

structure Code (ctx : Context) (allow : Bool) (x : Node) (path : List Nat)
    (tail : Bool) (p : ScriptBody) (locals : List JSString) : Prop where
  run : compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.block p locals)
  names : lexicallyDeclaredNames x = .ok locals
  facts : Facts allow x p

theorem block (granted : dup = true → Permits ctx root)
    (site : Site ctx root x) (yes : blockTest dup x = true)
    (ih : Children ctx root allow (blockLists x)) (path : List Nat) (tail : Bool) :
    ∃ p ns, Code ctx allow x path tail p ns := by
  unfold blockTest at yes
  split at yes
  · rename_i span env a b
    refine ⟨result (legacy ctx.realm ctx.cfg) [],lex [],
      Blocks.licensedBlock (blockApproval granted (.inl rfl) site.here yes) StatementAudit.Blocks.Normal.empty (l := (Node.terminal a).text)
        (u := (Node.terminal b).text)
        (ls := [.word (Node.terminal a).text,.word (Node.terminal b).text]) rfl (.inl ⟨rfl,rfl⟩),
      rfl,⟨_,rfl,rfl⟩,rfl,fun _ => ⟨rfl,rfl⟩⟩
  · rename_i span env a t e ys b
    let list := Node.production .StatementList t e ys
    have here := down site (by decide) (.tail _ (.head _))
    obtain ⟨ps,h⟩ := ih _ (.head _) here.here here.valid (1::path) tail
    have names : Normal (.production .Block span env [.terminal a,list,.terminal b]) ps := by
      obtain ⟨sc,eq,l,v⟩ := h.normal
      refine ⟨.same sc.normal,?_,l,v⟩
      change (do return Scopes.same (← scopes list).normal : Declarations.Result) = _
      unfold list; rw [eq];rfl
    have parts : pieces ctx.realm ctx.opts .Block [.terminal a,list,.terminal b] path ctx.cfg tail =
        .ok [.word (Node.terminal a).text,.items ps,.word (Node.terminal b).text] := by
      have run := h.run
      unfold compile at run
      simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,List.mapM_nil,
        show 0+1 = (1:Nat) from rfl,show Tail.child .Block [.terminal a,list,.terminal b] 1 = true from rfl,
        Bool.and_true,Bool.true_and,list,run]
      rfl
    refine ⟨_,_,Blocks.licensedBlock (blockApproval granted (.inl rfl) site.here yes) names parts (.inr rfl),?_,?_⟩
    · obtain ⟨_,eq,l,_⟩ := names
      unfold lexicallyDeclaredNames; rw [eq]; exact l
    · obtain ⟨_,eq,_,v⟩ := names
      exact ⟨⟨_,eq,v⟩,by simp only [blockVars,result,List.filter_filter,Bool.and_self],
        fun off => (h.closed off).flags⟩
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Exceptions
