module

public import Ecma262.Runtime.StatementAudit.SwitchItems

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Switch
open Grammar LoopAudit ScriptSyntax SourceCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

inductive Inputs (r : Realm) (opts : Options) (cfg : Config) (path : List Nat) :
    Nat → List Node → List Piece → Prop where
  | done : Inputs r opts cfg path i [] []
  | word (more : Inputs r opts cfg path (i+1) xs ps) :
      Inputs r opts cfg path i (.terminal t :: xs) (.word (Node.terminal t).text :: ps)
  | call (code : compile r opts x (i::path) cfg false = .ok p)
      (more : Inputs r opts cfg path (i+1) xs ps) : Inputs r opts cfg path i (x::xs) (p::ps)

variable {r : Realm} {opts : Options} {cfg c : Config} {n x y : Node} {s : Site}
    {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node} {path : List Nat}
    {ps : List Piece} {k : NT}

private def gather (r : Realm) (opts : Options) (cfg : Config) (path : List Nat)
    (i : Nat) (xs : List Node) :=
  ((Node.foldChildren (compileNode r opts) xs).zipIdx i).mapM fun (f,j) =>
    f (j::path) cfg false

private theorem Inputs.gathered (h : Inputs r opts cfg path i xs ps) :
    gather r opts cfg path i xs = .ok ps := by
  induction h with
  | done => rfl
  | word _ ih =>
    unfold gather at *
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [ih]
    rfl
  | call code _ ih =>
    unfold gather at *
    unfold compile at code
    rw [Node.foldChildren,List.zipIdx_cons,List.mapM_cons]
    simp only [ih,code]
    rfl

theorem Inputs.compiled (h : Inputs r opts cfg path 0 xs ps) (k : NT) (valid : (k == .IfStatement) = false) :
    pieces r opts k xs path cfg false = .ok ps := by
  have a := h.gathered
  simp [pieces,valid]
  exact a

def web (r : Realm) (cfg : Config) := (r.browser || cfg.annexB) && !cfg.strict

theorem compiled (kind : k ∈ [.CaseClause,.DefaultClause,.CaseClauses,.SwitchStatement])
    (valid : accepted r opts cfg (.production k ts ρ xs) = .ok ())
    (input : Inputs r opts cfg path 0 xs ps)
    (shape : (∃ w more, ps = .word w :: more) ∨ (∃ cs more, ps = .cases cs :: more)) :
    compile r opts (.production k ts ρ xs) path cfg false = switchPart (web r cfg) k ps := by
  unfold accepted at valid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with rfl|rfl|rfl|rfl
  all_goals
    conv =>
      lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
      change pieces r opts _ xs path cfg false
      rw [input.compiled _ rfl]
    rcases shape with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> rfl

theorem caseValid (valid : accepted r opts cfg (.production .CaseBlock ts ρ xs) = .ok ())
    (script : cfg.moduleGoal = false) :
    Grammar.LegacyFunctions.validBlock (.production .CaseBlock ts ρ xs) (web r cfg) = .ok true := by
  have eq : web r cfg = (!(cfg.moduleGoal || cfg.strict) && (cfg.annexB || r.browser)) := by
    simp only [web,script,Bool.false_or]
    cases r.browser <;> cases cfg.annexB <;> cases cfg.strict <;> rfl
  rw [eq]
  simp only [accepted,validStatementNode,Node.symbol] at valid
  cases h : Grammar.LegacyFunctions.validBlock (.production .CaseBlock ts ρ xs)
      (!(cfg.moduleGoal || cfg.strict) && (cfg.annexB || r.browser)) with
  | error => rw [h] at valid; cases valid
  | ok v => cases v <;> rw [h] at valid <;> first | rfl | cases valid

theorem caseCompiled (valid : accepted r opts cfg (.production .CaseBlock ts ρ xs) = .ok ())
    (script : cfg.moduleGoal = false) (input : Inputs r opts cfg path 0 xs ps) :
    compile r opts (.production .CaseBlock ts ρ xs) path cfg false =
      switchPart (web r cfg) .CaseBlock ps := by
  have pass := caseValid valid script
  unfold accepted at valid
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [valid]; whnf; arg 2
    change pieces r opts _ xs path cfg false
    rw [input.compiled _ rfl]
  change checkBlockNode (.production .CaseBlock ts ρ xs) (web r cfg)
    (switchPart (web r cfg) .CaseBlock ps) = _
  unfold checkBlockNode
  rw [pass]

def allParts (before : Cases) (fallback : Option ScriptBody) (after : Cases) :=
  before.map Prod.snd ++ fallback.toList ++ after.map Prod.snd

/-- The lexical check applies to one concatenation, in source order,
including the default body exactly where it occurred. -/
theorem block (valid : Grammar.LegacyFunctions.validBlock x legacy = .ok true)
    (names : Good (Declarations.scopes x) (allParts a d b)) :
    ∃ cases, switchBlock legacy a d b =
      .ok (.caseBlock (ScriptBody.list (allParts a d b)) cases) := by
  let ps := allParts a d b
  have no : (ScriptBody.list ps).usingDecl = false := names.flags.2
  have guard : legacy = true ∨
      (!decide (Blocks.lex ps).Nodup || (Blocks.lex ps).any (Blocks.vars ps).contains) = false := by
    cases legacy with
    | true => exact .inl rfl
    | false =>
      right
      obtain ⟨⟨sc,scope,l,v⟩,_⟩ := names
      have lx : lexicallyDeclaredNames x = .ok (Blocks.lex ps) := by
        unfold lexicallyDeclaredNames; rw [scope];exact l
      have vx : varDeclaredNames x = .ok (Blocks.vars ps) := by
        unfold varDeclaredNames; rw [scope];exact v
      simp only [Grammar.LegacyFunctions.validBlock,lx,vx,Bind.bind,Except.bind] at valid
      split at valid
      · cases valid
      rename_i clear
      split at valid
      · rename_i distinct
        simp [distinct,clear]
      · cases valid
  unfold ps allParts at no guard
  dsimp only [switchBlock]
  rw [no]
  rcases guard with rfl|good
  · exact ⟨_,checkBlock_legacy _ .CaseBlock _⟩
  · unfold checkBlock
    unfold Blocks.lex Blocks.vars at good
    simp only [Bool.false_eq_true,ite_false,good]
    cases legacy <;> exact ⟨_,rfl⟩

end Ecma262.Runtime.StatementAudit.Switch
