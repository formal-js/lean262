module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses.Bodies

@[expose] public section

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys : List ScriptBody} {path : List Nat} {m : Mode} {ps : List ScriptBody} {a b : Declarations.Result}

open StatementAudit (names_append)
def Clean (m : Mode) (ps : List ScriptBody) :=
  ∀ p ∈ ps, (m.blockContinue → p.freeContinue = false) ∧ p.usingDecl = false

/-- A switch consumes unlabelled breaks, unlike an ordinary block.
Clause bodies retain their lexical declarations for the common scope. -/
def Agrees (m : Mode) (source : Declarations.Result) (ps : List ScriptBody) :=
  (∃ sc, source = .ok sc ∧
    namesOf sc.normal.lexicalSources = .ok (StatementAudit.Blocks.lex ps) ∧
    namesOf sc.normal.variables = .ok (StatementAudit.Blocks.vars ps)) ∧ Clean m ps

theorem Agrees.append (p : Agrees m a xs) (q : Agrees m b ys) :
    Agrees m (StatementAudit.Switch.append a b) (xs ++ ys) := by
  obtain ⟨⟨l,rfl,ll,lv⟩,lc⟩ := p
  obtain ⟨⟨r,rfl,rl,rv⟩,rc⟩ := q
  rw [Agrees,StatementAudit.Blocks.lex_append,StatementAudit.Blocks.vars_append]
  exact ⟨⟨l.append r,rfl,names_append ll rl,names_append lv rv⟩,
    by simpa only [Clean,List.forall_mem_append] using And.intro lc rc⟩

theorem Agrees.normal (p : Agrees m a xs) : Agrees m (StatementAudit.Switch.normal a) xs := by
  obtain ⟨⟨l,rfl,ll,lv⟩,lc⟩ := p
  exact ⟨⟨.same l.normal,rfl,ll,lv⟩,lc⟩

theorem Agrees.flags (p : Agrees m a xs) :
    (m.blockContinue → (ScriptBody.list xs).freeContinue = false) ∧ (ScriptBody.list xs).usingDecl = false := by
  simp only [ScriptBody.list,List.any_eq_false,← Bool.eq_false_iff]
  exact ⟨fun h x mem => (p.2 x mem).1 h,fun x m => (p.2 x m).2⟩

theorem Agrees.group (p : Agrees m a xs) : Agrees m (StatementAudit.Switch.normal a) [ScriptBody.list xs] := by
  have flags := p.flags
  obtain ⟨⟨l,eq,ll,lv⟩,lc⟩ := p.normal
  refine ⟨⟨l,eq,?_,?_⟩,by simpa [Clean] using flags⟩
  · simp only [StatementAudit.Blocks.lex,blockNames,ScriptBody.list,blockDecls,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact ll
  · simp only [StatementAudit.Blocks.vars,blockVars,ScriptBody.list,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact lv

theorem Agrees.empty : Agrees m (.ok (.same {})) [{code := .empty}] :=
  ⟨⟨_,rfl,rfl,rfl⟩,by simp [Clean]⟩


theorem listed (h : Items r opts (underSwitch m) x)
    (no : StatementErrors.containsUsing x = false) (path : List Nat) :
    ∃ ps, compile r opts x path (ModuleBody.cfg r) false = .ok (.items ps) ∧
      Agrees m (scopes x) ps := by
  obtain ⟨ps,code,sc,flags,clear⟩ := h path
  refine ⟨ps,code,sc,?_⟩
  have continues := flags.2
  have usingFalse := clear no
  simp only [ScriptBody.list,List.any_eq_false,← Bool.eq_false_iff] at continues usingFalse
  exact fun b mem => ⟨fun q => continues q b mem,usingFalse b mem⟩

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
