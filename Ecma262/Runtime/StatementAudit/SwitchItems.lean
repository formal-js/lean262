module

public import Ecma262.Runtime.StatementAudit.SwitchGrammar

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar LoopAudit ScriptSyntax SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Clean (ps : List ScriptBody) :=
  ∀ p ∈ ps, p.freeContinue = false ∧ p.usingDecl = false

/-- A switch consumes unlabelled breaks, unlike an ordinary block.
Clause bodies retain their lexical declarations for the common scope. -/
def Good (source : Declarations.Result) (ps : List ScriptBody) :=
  (∃ sc, source = .ok sc ∧
    namesOf sc.normal.lexicalSources = .ok (Blocks.lex ps) ∧
    namesOf sc.normal.variables = .ok (Blocks.vars ps)) ∧ Clean ps

def append (p q : Declarations.Result) : Declarations.Result := do
  return (← p).append (← q)

def normal (p : Declarations.Result) : Declarations.Result := do
  return Scopes.same (← p).normal

theorem Good.append (p : Good a xs) (q : Good b ys) :
    Good (Switch.append a b) (xs ++ ys) := by
  obtain ⟨⟨l,rfl,ll,lv⟩,lc⟩ := p
  obtain ⟨⟨r,rfl,rl,rv⟩,rc⟩ := q
  rw [Good,Blocks.lex_append,Blocks.vars_append]
  exact ⟨⟨l.append r,rfl,names_append ll rl,names_append lv rv⟩,
    by simpa only [Clean,List.forall_mem_append] using And.intro lc rc⟩

theorem Good.normal (p : Good a xs) : Good (Switch.normal a) xs := by
  obtain ⟨⟨l,rfl,ll,lv⟩,lc⟩ := p
  exact ⟨⟨.same l.normal,rfl,ll,lv⟩,lc⟩

theorem Good.flags (p : Good a xs) :
    (ScriptBody.list xs).freeContinue = false ∧ (ScriptBody.list xs).usingDecl = false := by
  simp only [ScriptBody.list,List.any_eq_false,← Bool.eq_false_iff]
  exact ⟨fun x m => (p.2 x m).1,fun x m => (p.2 x m).2⟩

theorem Good.group (p : Good a xs) : Good (Switch.normal a) [ScriptBody.list xs] := by
  have flags := p.flags
  obtain ⟨⟨l,eq,ll,lv⟩,lc⟩ := p.normal
  refine ⟨⟨l,eq,?_,?_⟩,by simpa [Clean] using flags⟩
  · simp only [Blocks.lex,blockNames,ScriptBody.list,blockDecls,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact ll
  · simp only [Blocks.vars,blockVars,ScriptBody.list,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact lv

theorem Good.empty : Good (.ok (.same {})) [{code := .empty}] :=
  ⟨⟨_,rfl,rfl,rfl⟩,by simp [Clean]⟩

def Part (r : Realm) (opts : Options) (cfg : Config) (x : Node) (s : Site) :=
  ∃ p : ScriptBody, compile r opts s.tree s.path cfg s.tail = .ok (.body p) ∧
    Blocks.Normal x [p] ∧ p.freeContinue = false ∧
    p.usingDecl = StatementErrors.containsUsing x

structure Children (r : Realm) (opts : Options) (n : Node) (s : Site) : Prop where
  expr : ∀ {path ts ρ xs}, Visit r n s path (.production .Expression ts ρ xs) →
    ∃ e, compile r opts (.production .Expression ts ρ xs) path (config r (base r) n) false =
      .ok (.expr e)
  items : ∀ {path ts ρ xs}, Visit r n s path (.production .StatementList ts ρ xs) →
    ∀ z pos child, Direct (.production .StatementList ts ρ xs) path z pos →
    Focus (base r) .StatementListItem z pos false child →
    Origin (base r) child.tree → AnnexC.occurrence n child.path.reverse = some child.tree →
    Inherit n child.path child.tree → StatementErrors.containsUsing z = false →
    Part r opts (config r (base r) n) z child

def Ready (r : Realm) (opts : Options) (n _y : Node) (s : Site) (k : NT) :=
  k = .SwitchStatement → Children r opts n s

variable {r : Realm} {opts : Options} {cfg c : Config} {n x y : Node} {s : Site}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {path : List Nat}
    {sites : List Site}

private theorem assemble (form : Order c x path flag sites)
    (ready : ∀ z pos child, Direct x path z pos → Focus c .StatementListItem z pos false child →
      ∃ p, compile r opts child.tree child.path cfg child.tail = .ok (.body p) ∧ Good (scopes z) [p])
    (off : flag = false) :
    ∃ ps, sites.mapM (read r opts cfg) = .ok ps ∧ Good (scopes x) ps := by
  induction form with
  | first one =>
    subst_vars
    obtain ⟨p,ok,names⟩ := ready _ _ _ .first one
    obtain ⟨_,_,_,rfl⟩ := one.production
    exact ⟨[p],compiled_iff.mpr (.cons ok .nil),names⟩
  | more prior item ih =>
    subst_vars
    obtain ⟨ps,ok,names⟩ := ih (fun y i s found => ready y i s (.prior found)) rfl
    obtain ⟨p,end',last⟩ := ready _ _ _ .last item
    obtain ⟨_,_,_,rfl⟩ := prior.production
    obtain ⟨_,_,_,rfl⟩ := item.production
    exact ⟨ps ++ [p],Order.append ok end',names.append last⟩

theorem list (ready : Children r opts n s)
    (visit : Visit r n s path (.production .StatementList ts ρ xs))
    (off : ρ .Return = false)
    (no : StatementErrors.containsUsing (.production .StatementList ts ρ xs) = false) :
    ∃ ps, compile r opts (.production .StatementList ts ρ xs) path (config r (base r) n) false =
      .ok (.items ps) ∧ Good (scopes (.production .StatementList ts ρ xs)) ps := by
  have form := visit.items off
  obtain ⟨_,order⟩ := StatementAudit.order form path false
  rw [order.value]
  obtain ⟨ps,done,good⟩ := assemble (r := r) (opts := opts) (cfg := config r (base r) n)
      order (by
        intro z pos child d p
        have clear := Ecma262.Runtime.StatementAudit.Direct.containsUsing_false d no
        obtain ⟨part,code,names,ct,u⟩ := ready.items visit z pos child d p
          (p.evidence (d.generated form)) (p.found (d.found visit.found))
          (p.inherit_mode (d.inherit_mode visit.inherited)) clear
        exact ⟨part,code,names,by simpa [Clean] using And.intro ct (u.trans clear)⟩) rfl
  rw [done]
  exact ⟨ps,rfl,good⟩

end Ecma262.Runtime.StatementAudit.Switch
