module

public import Ecma262.Runtime.EvalCoverage.Context
public import Ecma262.Runtime.EvalCoverage.Using
public import Ecma262.Runtime.EvalCoverage.Legacy
public import Ecma262.Runtime.DynamicAudit.Eval

@[expose] public section

namespace Ecma262.Runtime.EvalCoverage
open Grammar SourceCode StrictMode AnnexC ScriptSyntax
open ExpressionCoverage ExpressionCoverage.FunctionLists
open ExpressionCoverage.FunctionLists.Nested (Site)
open LegacyAudit (Pass)
open StatementAudit.Hoistable (operands)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {ctx : ExpressionCoverage.Context} {x y n : Node} {k : NT} {src : Source}
  {d : Option EvalContext} {r : Realm} {opts : Options} {path : List Nat}
  {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
open StatementAudit (tree inner lexical variables)
open DynamicAudit

theorem names {parts : List ScriptBody} {c : Config} {sites : List StatementAudit.Site}
    (ok : Accepted (.eval d) (sourceFeatures r opts) src (tree ts us ρ σ x))
    (ord : StatementAudit.Order c x [0,0] false sites) (matched : StatementAudit.Matches x parts) :
    (ScriptBody.list parts).namesValid = true := by
  have top := ((sequence_ok _ _).mp ok.errors).2
  unfold tree at top
  simp only [checkTopLevel,sequence_ok] at top
  have ready : checkScope (inner us σ x) = .ok () := top.1
  obtain ⟨lex,vars⟩ := matched.body (us := us) (σ := σ) ord
  simp only [checkScope,lex,vars,Bind.bind,Except.bind] at ready
  split at ready
  · contradiction
  · rename_i good
    change (decide (lexical parts).Nodup && !(lexical parts).any (variables parts).contains) = true
    simpa using good

theorem translated (ok : Accepted (.eval d) (sourceFeatures r opts) src n)
    (nonempty : n.children.isEmpty = false) :
    ∃ b code, EvalTranslation r opts ((Entry.eval d).origin.initial n) n b code := by
  have site := root ok
  have args := expressions ok
  have v := valid ok
  have ready : runtimeCoversReady n = true := by
    rw [runtimeCoversReady_eq,Supplemental.normalize_complete ok.parsed.complete,ok.parsed.complete]
  cases StatementAudit.source ok.parsed with
  | empty => contradiction
  | @body x ts ρ us σ sequence =>
    obtain ⟨sites,ord⟩ := StatementAudit.order sequence [0,0] false
    obtain ⟨labels,legal⟩ := checked ok ord.kind
    obtain ⟨_,_,_,rfl⟩ := ord.production
    have sub := site.down ⟨[0,0],rfl⟩
    have vBody := v.child (.head _) (fun _ => by cases (context _ _ _ _).cfg.strict <;> rfl)
    have vList := vBody.child (.head _) (fun _ => by cases (context _ _ _ _).cfg.strict <;> rfl)
    have safe := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Total.noJump labels)).1).1
    obtain ⟨_,generated⟩ := Total.generated sub
    have yes := Total.listShape (test := Nested.accepts) generated safe
      (fun pos _ => Total.itemCoverage (sub.down pos))
    obtain ⟨parts,res⟩ := compile_list (Nested.supplied args site) yes ⟨[0,0],rfl⟩ vList [0,0] false
    obtain ⟨code,saved⟩ := legacy ok (ScriptBody.list parts)
    refine ⟨_,code,nonempty,labels,?_,?_,saved⟩
    · unfold translateBody
      have tail : ∀ a t e cs, Tail.functionRoot a (.production .Script t e cs) = false := by
        intro a t e cs; cases a <;> rfl
      simp only [ready,Bool.not_true,Bool.false_eq_true,ite_false,tail]
      exact StatementAudit.script_compile (ts := ts) (ρ := ρ) (answer := .ok (ScriptBody.list parts))
        (StatementAudit.body_compile (us := us) (σ := σ) (xs := .ok parts) res.run legal rfl)
    · have zero := noUsing ok site args v res
      have clean := names ok ord res.matched
      rw [clean]
      change (parts.any ScriptBody.freeBreak || parts.any ScriptBody.freeContinue ||
        parts.any ScriptBody.usingDecl || !true) = false
      rw [res.noBreak,res.noContinue,zero]
      rfl

end Ecma262.Runtime.EvalCoverage
