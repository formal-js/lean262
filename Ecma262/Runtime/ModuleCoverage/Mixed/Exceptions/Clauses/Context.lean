module

public import Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions

@[expose] public section

/-! Switch clauses, blocks and loop bodies have different jump contexts.
A switch absorbs bare break but does not independently permit continue.
Each iteration body permits both. -/

namespace Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
open Grammar Declarations ScriptSyntax SourceCode LoopAudit
open ExpressionCoverage (Within)
open StatementAudit (namesOnly compile_wrapper)
open StatementAudit.Blocks (Normal lex vars legacy result)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

structure Mode where
  blockBreak : Bool
  blockContinue : Bool

def top : Mode := ⟨true,true⟩
def iteration : Mode := ⟨false,false⟩
def underSwitch (m : Mode) : Mode := ⟨false,m.blockContinue⟩

variable {r : Realm} {opts : Options} {src : Source} {n x y z : Node} {c : Config}
    {k : NT} {ts us vs ws kw lp rp colon sep semi : Grammar.Stream} {ρ σ τ υ : Env}
    {xs ys zs : List Node} {path : List Nat} {m : Mode} {ps : List ScriptBody} {b : ScriptBody}


def Flags (m : Mode) (b : ScriptBody) :=
  (m.blockBreak → b.freeBreak = false) ∧ (m.blockContinue → b.freeContinue = false)

theorem Flags.any (h : Good b) : Flags m b := ⟨fun _ => h.1,fun _ => h.2⟩

theorem Flags.append {bs : List ScriptBody} (a : Flags m (ScriptBody.list ps))
    (b : Flags m (ScriptBody.list bs)) : Flags m (ScriptBody.list (ps ++ bs)) := by
  have e₁ : (ScriptBody.list (ps ++ bs)).freeBreak =
      ((ScriptBody.list ps).freeBreak || (ScriptBody.list bs).freeBreak) := by
    simp [ScriptBody.list]
  have e₂ : (ScriptBody.list (ps ++ bs)).freeContinue =
      ((ScriptBody.list ps).freeContinue || (ScriptBody.list bs).freeContinue) := by
    simp [ScriptBody.list]
  exact ⟨fun q => by rw [e₁,a.1 q,b.1 q]; rfl,fun q => by rw [e₂,a.2 q,b.2 q]; rfl⟩

theorem Flags.one (h : Flags m b) : Flags m (ScriptBody.list [b]) := by
  simpa [Flags,ScriptBody.list] using h

theorem Flags.pair {a : ScriptBody} (h : Flags m a) (i : Flags m b) :
    Flags m (ScriptBody.list [a,b]) := h.one.append i.one

def Code (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ path, ∃ b ds, compile r opts x path (ModuleBody.cfg r) false = .ok (.body b) ∧
    namesOnly x ds ∧ While.Exported ds b.variables ∧ blockDecls b = [] ∧
    Flags m b ∧ b.usingDecl = false

theorem Code.raw (h : Code r opts m x) : While.Code r opts false x := by
  intro path
  obtain ⟨b,ds,run,sc,exp,blank,_⟩ := h path
  exact ⟨b,ds,run,sc,exp,blank,by simp⟩

theorem Code.closed (h : Code r opts top x) : Bindings.Body r opts x := by
  intro path
  obtain ⟨b,_,run,_,_,_,flags,_⟩ := h path
  exact ⟨b,run,flags.1 rfl,flags.2 rfl⟩

theorem enrich (facts : While.Code r opts false x)
    (body : ∀ path, ∃ b, compile r opts x path (ModuleBody.cfg r) false = .ok (.body b) ∧
      Flags m b ∧ b.usingDecl = false) : Code r opts m x := by
  intro path
  obtain ⟨b,ds,run,sc,exp,blank,_⟩ := facts path
  obtain ⟨b',done,good⟩ := body path
  cases run.symm.trans done
  exact ⟨b,ds,run,sc,exp,blank,good⟩

def Item (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ path, ∃ b, compile r opts x path (ModuleBody.cfg r) false = .ok (.body b) ∧
    Normal x [b] ∧ Flags m b ∧ (StatementErrors.containsUsing x = false → b.usingDecl = false)

def Items (r : Realm) (opts : Options) (m : Mode) (x : Node) : Prop :=
  ∀ path, ∃ ps, compile r opts x path (ModuleBody.cfg r) false = .ok (.items ps) ∧
    Normal x ps ∧ Flags m (ScriptBody.list ps) ∧
      (StatementErrors.containsUsing x = false → (ScriptBody.list ps).usingDecl = false)

theorem Item.raw (h : Item r opts m x) : While.Item r opts x := by
  intro path
  obtain ⟨b,run,sc,_⟩ := h path
  exact ⟨b,run,sc⟩

theorem Items.raw (h : Items r opts m x) : While.Items r opts x := by
  intro path
  obtain ⟨ps,run,sc,_⟩ := h path
  exact ⟨ps,run,sc⟩

end Ecma262.Runtime.ModuleCoverage.Mixed.Exceptions.Clauses
