module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch.Cases

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
open Grammar ScriptSyntax LoopAudit Declarations
open StaticSeries (Site)
open StatementAudit.Blocks (Normal lex vars)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {offer : Node → Bool} {ctx : Context} {root x y z : Node} {ts us vs ws kw lp rp sep semi : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys zs : List Node} {path : List Nat} {tail allow : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List Piece}
  {k j : NT}

open StatementAudit.Switch (web allParts)

/-- The lexical check applies to one concatenation, in source order,
including the default body exactly where it occurred. -/
theorem sharedScope {legacy : Bool} (valid : Grammar.LegacyFunctions.validBlock x legacy = .ok true)
    (names : Agrees allow (Declarations.scopes x) (allParts a d b)) :
    ∃ cases, switchBlock legacy a d b =
      .ok (.caseBlock (ScriptBody.list (allParts a d b)) cases) := by
  let ps := allParts a d b
  have no : (ScriptBody.list ps).usingDecl = false := names.flags.2
  have guard : legacy = true ∨
      (!decide (StatementAudit.Blocks.lex ps).Nodup || (StatementAudit.Blocks.lex ps).any (StatementAudit.Blocks.vars ps).contains) = false := by
    cases legacy with
    | true => exact .inl rfl
    | false =>
      right
      obtain ⟨⟨sc,scope,l,v⟩,_⟩ := names
      have lx : lexicallyDeclaredNames x = .ok (StatementAudit.Blocks.lex ps) := by
        unfold lexicallyDeclaredNames; rw [scope];exact l
      have vx : varDeclaredNames x = .ok (StatementAudit.Blocks.vars ps) := by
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
    unfold StatementAudit.Blocks.lex StatementAudit.Blocks.vars at good
    simp only [Bool.false_eq_true,ite_false,good]
    cases legacy <;> exact ⟨_,rfl⟩

def Built (ctx : Context) (allow : Bool) (path : List Nat) (tail : Bool) (node : Node) :=
  ∃ ps cases, compile ctx.realm ctx.opts node path ctx.cfg tail =
    .ok (.caseBlock (ScriptBody.list ps) cases) ∧ Agrees allow (scopes node) ps

private theorem join (valid : Blocks.Authorized ctx.realm ctx.cfg (.production .CaseBlock ts ρ xs))
    (input : Inputs ctx.realm ctx.opts ctx.cfg path .CaseBlock xs tail 0 xs ps)
    (a : Cases) (d : Option ScriptBody) (b : Cases)
    (step : switchPart (web ctx.realm ctx.cfg) .CaseBlock ps = switchBlock (web ctx.realm ctx.cfg) a d b)
    (names : Agrees allow (scopes (.production .CaseBlock ts ρ xs)) (allParts a d b)) :
    Built ctx allow path tail (.production .CaseBlock ts ρ xs) := by
  obtain ⟨cases,done⟩ := sharedScope (legacy := web ctx.realm ctx.cfg) valid.runtime names
  exact ⟨_,cases,(caseCompiled valid input).trans (step.trans done),names⟩


theorem assembleBlock (site : Site ctx root x) (checked : StaticSeries.Checked root)
    (added : Offered ctx root offer)
    (ih : Supply (Nested ctx root allow) x) (valid : Blocks.Authorized ctx.realm ctx.cfg x) (test : blockTest offer x = true) (path : List Nat) (tail : Bool) : Built ctx allow path tail x := by
  unfold blockTest at test
  split at test
  · apply join valid (.word (.word .done)) [] none [] rfl
    exact ⟨⟨.same {},rfl,rfl,rfl⟩,by simp [Clean,allParts]⟩
  · obtain ⟨cs,a,l⟩ := clauses (down site (by decide) (.tail _ (.head _))) checked added
      (ih.down rfl (.tail _ (.head _))) test (1::path) tail
    apply join valid (.word (.pass rfl a (.word .done))) cs none [] rfl
    simp only [allParts,List.map_nil,Option.toList_none,List.append_nil]
    exact l.normal
  · obtain ⟨p,d,m⟩ := fallback (down site (by decide) (.tail _ (.head _))) checked added
      (ih.down rfl (.tail _ (.head _))) test (1::path) tail
    exact join valid (.word (.pass rfl d (.word .done))) [] (some p) [] rfl m.normal
  · obtain ⟨t0,t1⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨p,d,m⟩ := fallback (down site (by decide) (.tail _ (.head _))) checked added
      (ih.down rfl (.tail _ (.head _))) t0 (1::path) tail
    obtain ⟨cs,b,u⟩ := clauses (down site (by decide) (.tail _ (.tail _ (.head _)))) checked added
      (ih.down rfl (.tail _ (.tail _ (.head _)))) t1 (2::path) tail
    exact join valid (.word (.pass rfl d (.pass rfl b (.word .done)))) [] (some p) cs rfl
      (m.append u).normal
  · obtain ⟨t0,t1⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨cs,a,l⟩ := clauses (down site (by decide) (.tail _ (.head _))) checked added
      (ih.down rfl (.tail _ (.head _))) t0 (1::path) tail
    obtain ⟨p,d,m⟩ := fallback (down site (by decide) (.tail _ (.tail _ (.head _)))) checked added
      (ih.down rfl (.tail _ (.tail _ (.head _)))) t1 (2::path) tail
    apply join valid (.word (.pass rfl a (.pass rfl d (.word .done)))) cs (some p) [] rfl
    simp only [allParts,List.map_nil,List.append_nil]
    exact (l.append m).normal
  · simp only [Bool.and_eq_true] at test
    obtain ⟨⟨t0,t1⟩,t2⟩ := test
    obtain ⟨cs,a,l⟩ := clauses (down site (by decide) (.tail _ (.head _))) checked added
      (ih.down rfl (.tail _ (.head _))) t0 (1::path) tail
    obtain ⟨p,d,m⟩ := fallback (down site (by decide) (.tail _ (.tail _ (.head _)))) checked added
      (ih.down rfl (.tail _ (.tail _ (.head _)))) t1 (2::path) tail
    obtain ⟨ds,b,u⟩ := clauses (down site (by decide) (.tail _ (.tail _ (.tail _ (.head _))))) checked added
      (ih.down rfl (.tail _ (.tail _ (.tail _ (.head _))))) t2 (3::path) tail
    exact join valid (.word (.pass rfl a (.pass rfl d (.pass rfl b (.word .done)))))
      cs (some p) ds rfl ((l.append m).append u).normal
  · contradiction

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Flow.Switch
