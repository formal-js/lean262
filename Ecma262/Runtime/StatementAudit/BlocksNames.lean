module

public import Ecma262.Runtime.StatementAudit.Outstanding

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Blocks
open Grammar Declarations ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg c : Config} {x y : Node} {s : Site}
    {path : List Nat} {parts : List ScriptBody} {part : ScriptBody}
    {ts us : Grammar.Stream} {ρ σ : Env} {sites : List Site}

/-- Functions in a block are lexical declarations. Only the remaining
var-scoped entries can cross the block boundary. -/
def lex (ps : List ScriptBody) := blockNames (ScriptBody.list ps)
def vars (ps : List ScriptBody) := (blockVars (ScriptBody.list ps)).flatMap IR.VarDecl.names

def Normal (node : Node) (ps : List ScriptBody) : Prop :=
  ∃ sc, scopes node = .ok sc ∧
    namesOf sc.normal.lexicalSources = .ok (lex ps) ∧
    namesOf sc.normal.variables = .ok (vars ps)

theorem lex_append (ps qs : List ScriptBody) : lex (ps ++ qs) = lex ps ++ lex qs := by
  simp only [lex,blockNames,ScriptBody.list,blockDecls,List.flatMap_append]

theorem vars_append (ps qs : List ScriptBody) : vars (ps ++ qs) = vars ps ++ vars qs := by
  simp only [vars,blockVars,ScriptBody.list,List.flatMap_append,List.filter_append]

theorem Normal.first (one : Focus c .StatementListItem x path tail s) (ok : Normal x [part]) :
    Normal (.production .StatementList ts ρ [x]) [part] := by
  obtain ⟨_,_,_,rfl⟩ := one.production
  exact ok

theorem Normal.more (prior : Order c x a tail sites)
    (one : Focus c .StatementListItem y b u s)
    (left : Normal x parts) (right : Normal y [part]) :
    Normal (.production .StatementList ts ρ [x,y]) (parts ++ [part]) := by
  obtain ⟨_,_,_,rfl⟩ := prior.production
  obtain ⟨_,_,_,rfl⟩ := one.production
  obtain ⟨l,el,ll,vl⟩ := left
  obtain ⟨d,ed,ld,vd⟩ := right
  refine ⟨l.append d,?_,?_,?_⟩
  · change (do return (← scopes _).append (← scopes _) : Declarations.Result) = _
    rw [el,ed]; rfl
  · rw [lex_append]
    exact names_append ll ld
  · rw [vars_append]
    exact names_append vl vd

theorem Normal.enclose (p : Order c x path false sites) (ok : Normal x parts) :
    Normal (.production .Block ts ρ [.terminal a,x,.terminal b]) parts := by
  obtain ⟨_,_,_,rfl⟩ := p.production
  obtain ⟨l,el,ll,vl⟩ := ok
  refine ⟨.same l.normal,?_,ll,vl⟩
  change (do return Scopes.same (← scopes _).normal : Declarations.Result) = _
  rw [el]; rfl

theorem Normal.empty : Normal (.production .Block ts ρ [.terminal a,.terminal b]) [] :=
  ⟨.same {},rfl,rfl,rfl⟩

def Closed (ps : List ScriptBody) :=
  ∀ p ∈ ps, p.freeBreak = false ∧ p.freeContinue = false

theorem Closed.flags (ok : Closed parts) :
    (ScriptBody.list parts).freeBreak = false ∧ (ScriptBody.list parts).freeContinue = false := by
  simp only [ScriptBody.list,List.any_eq_false,← Bool.eq_false_iff]
  exact ⟨fun p m => (ok p m).1,fun p m => (ok p m).2⟩

/-- Direct items of a block need no ban on using declarations. Their
resources are disposed of by the enclosing block statement. -/
def Part (r : Realm) (opts : Options) (cfg : Config) (y : Node) (s : Site) :=
  ∃ p : ScriptBody, compile r opts s.tree s.path cfg s.tail = .ok (.body p) ∧
    Normal y [p] ∧ p.freeBreak = false ∧ p.freeContinue = false

def Each (r : Realm) (opts : Options) (cfg c : Config) (x : Node) (path : List Nat) :=
  ∀ y pos s, Direct x path y pos → Focus c .StatementListItem y pos false s →
    Part r opts cfg y s

theorem assemble (form : Order c x path false sites) (ready : Each r opts cfg c x path) :
    ∃ ps, compile r opts x path cfg false = .ok (.items ps) ∧ Normal x ps ∧ Closed ps := by
  suffices ∃ ps, sites.mapM (read r opts cfg) = .ok ps ∧ Normal x ps ∧ Closed ps by
    obtain ⟨ps,ok,names,clean⟩ := this
    rw [form.value,ok]
    exact ⟨ps,rfl,names,clean⟩
  generalize e : false = flag at form
  induction form with
  | first one =>
    subst_vars
    obtain ⟨p,ok,names,good⟩ := ready _ _ _ .first one
    exact ⟨[p],compiled_iff.mpr (.cons ok .nil),.first one names,by simpa [Closed] using good⟩
  | more prior item ih =>
    subst_vars
    obtain ⟨ps,ok,names,good⟩ := ih (fun y i s found => ready y i s (.prior found)) rfl
    obtain ⟨p,end',last,extra⟩ := ready _ _ _ .last item
    exact ⟨ps ++ [p],Order.append ok end',.more prior item names last,
      by simpa only [Closed,List.forall_mem_append,List.forall_mem_singleton] using And.intro good extra⟩

end Ecma262.Runtime.StatementAudit.Blocks
