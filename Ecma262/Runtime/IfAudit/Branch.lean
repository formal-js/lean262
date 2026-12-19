module

public import Ecma262.Runtime.IfAudit.Grammar
public import Ecma262.Runtime.Script
public import Ecma262.Runtime.LoopAudit.Scope

@[expose] public section

namespace Ecma262.Runtime.IfAudit
open Grammar ScriptSyntax ReferenceRecords

variable {δ : Dispatch} {r : Realm} {cfg : Config} {opts : Options} {path : List Nat}
  {ts : Stream} {ρ : Env} {a : Arm} {s : ScriptBody} {f : Phrase}

def legacy (cfg : Config) : Bool := cfg.annexB && !(cfg.strict || cfg.moduleGoal)

def Arm.legal (cfg : Config) (a : Arm) : Bool :=
  match a.kind with
  | .statement => !isLabelledFunction a.node
  | .declaration => legacy cfg

def Phrase.legal (cfg : Config) (f : Phrase) :=
  f.yes.legal cfg && f.no.all (fun alt => alt.2.legal cfg)

def localCheck (r : Realm) (opts : Options) (cfg : Config) (node : Node) :=
  validStatementNode {cfg with annexB := cfg.annexB || r.browser}
    (r.browser || opts.legacyCallTargets) (r.browser || opts.legacyCatchVar) node

/-- The statement-specific test checks both arms. In particular an
unreachable labelled function is still an early error. -/
theorem local_check :
    localCheck r opts cfg (.production .IfStatement ts ρ f.nodes) =
      if f.legal {cfg with annexB := cfg.annexB || r.browser} then .ok ()
      else .error .syntaxError := by
  rcases f with ⟨kw,lp,test,params,below,rp,⟨yes,ys,ye,yc⟩,_|⟨otherwise,⟨no,ns,ne,nc⟩⟩⟩
  all_goals cases yes
  all_goals try cases no
  all_goals
    simp [localCheck,validStatementNode,Phrase.legal,Phrase.nodes,Phrase.test,Arm.legal,
      Arm.node,Kind.nt,StatementErrors.direct,Node.children,Node.symbol,legacy]
    repeat' first | rfl | split
    all_goals first | rfl | grind

theorem legal_browser (allowed : f.legal cfg = true) :
    f.legal {cfg with annexB := cfg.annexB || r.browser} = true := by
  have keep (a : Arm) (ok : a.legal cfg = true) :
      a.legal {cfg with annexB := cfg.annexB || r.browser} = true := by
    unfold Arm.legal at *
    cases kind : a.kind <;> simp [kind,legacy] at ok ⊢ <;> grind
  rw [Phrase.legal,Bool.and_eq_true] at *
  refine ⟨keep _ allowed.1,?_⟩
  have last := allowed.2
  cases other : f.no with
  | none => rfl
  | some pair => rw [other] at last; exact keep _ last

/-- A singleton block uses its own declaration instantiation and removes
the declaration from the surrounding ordinary var list. Its activation
path is still the one in the unmodified source tree. -/
def singleton (fn : ScriptBody) : ScriptBody :=
  let body := ScriptBody.list [fn]
  let exec := blockCode (blockDecls body) [fn.code] true
  {body.nested exec with variables := blockVars body}

def Arm.body (a : Arm) (s : ScriptBody) : ScriptBody :=
  match a.kind with
  | .statement => s
  | .declaration => singleton s

theorem arm (legal : a.legal cfg = true) :
    ifArm cfg (some a.node) (.body s) = .ok (.body (a.body s)) := by
  rcases a with ⟨(_|_),ts,env,children⟩
  · rfl
  simp [Arm.legal,legacy] at legal
  obtain ⟨enabled,sloppy,script⟩ := legal
  simp only [ifArm,Arm.node,Kind.nt,enabled,sloppy,script,block_legacy]
  rfl

theorem explicit_block (legacyOn : legacy cfg = true) :
    (do
      let b ← ScriptSyntax.production r cfg opts .Block
        [.word [123],.items [s],.word [125]]
      ScriptSyntax.production r cfg opts .BlockStatement [b]) =
      .ok (.body (singleton s)) := by
  simp [legacy] at legacyOn
  obtain ⟨enabled,sloppy,_⟩ := legacyOn
  simp only [ScriptSyntax.production,StmtKind.of,enabled,sloppy,Bool.or_true,
    Bool.not_false,Bool.true_and,block_legacy]
  rfl

theorem synthetic_block (path : List Nat) (n : JSString) (make : IR.FunctionDecl) :
    singleton {code := .legacyFunction path n,variables := [.function n make]} =
      {code := blockCode [.function n make] [.legacyFunction path n] true} := rfl

/-- Evaluation at an activated site obtains the current block binding
and copies it into the variable environment. An inactive site produces
the empty normal completion without performing either operation. -/
def transfer (δ : Dispatch) (path : List Nat) (n : JSString) : Effect Completion :=
  fun h final out => ∃ ctx, h.contexts.head? = some ctx ∧
    if path ∈ ctx.legacyFunctions then
      ∃ vars block, ctx.variableEnv = some vars ∧ ctx.lexical = some block ∧
        (followed (fun h final out => EnvironmentRecords.Read δ h (block,n,false) final out)
          fun v => followed (run δ (setMutableBinding vars n v false)) fun _ =>
            success (.normal none)) h final out
    else success (.normal none) h final out

theorem run_transfer (n : JSString) :
    run δ (Runtime.LegacyFunctions.evaluate path n) = transfer δ path n := by
  funext h final out
  apply propext
  change Runs δ _ _ _ _ ↔ _
  simp only [Runtime.LegacyFunctions.evaluate,Bind.bind,EnvironmentRecords.context_iff,transfer]
  apply exists_congr
  intro ctx
  apply and_congr_right
  intro _
  by_cases active : path ∈ ctx.legacyFunctions
  · simp only [List.contains_iff_mem,active,ite_true,EnvironmentRecords.required_iff]
    have read (block : EnvId) :
        (fun h final out => EnvironmentRecords.Read δ h (block,n,false) final out) =
        run δ (getBindingValue block n false) := by
      funext h final out
      exact propext EnvironmentRecords.read_value_iff.symm
    simp only [read,←run_done (δ := δ),←run_bind]
    simp only [run]
    constructor
    · rintro ⟨vars,ve,block,be,ran⟩
      exact ⟨vars,block,ve,be,ran⟩
    · rintro ⟨vars,block,ve,be,ran⟩
      exact ⟨vars,ve,block,be,ran⟩
  · simp only [List.contains_iff_mem,active,ite_false,pure]
    exact EnvironmentRecords.finish_iff

end Ecma262.Runtime.IfAudit
