module

public import Ecma262.Runtime.ExpressionCoverage.Arrow.Descent
public import Ecma262.Runtime.StatementAudit.Hoistable.Operands

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Arrow
open Grammar SourceCode AnnexC StrictMode ScriptSyntax ArrowAudit ParameterAudit
open LegacyAudit (Pass)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {ctx : Context} {k : NT} {x n head params body : Node}
    {src : Source} {cfg : Config} {strict : Bool} {path addr : List Nat}
    {r : Realm} {opts : Options} {f : Frame}

private theorem formal (ok : Accepted .script (sourceFeatures r opts) src n)
    (mod : cfg.moduleGoal = false) (layout : Layout .ArrowFormalParameters f)
    (seen : StatementAudit.Hoistable.Seen n (f.node .ArrowFormalParameters) cfg.strict)
    (names : Pass (boundNames (f.node .ArrowFormalParameters)))
    (more : StatementAudit.Hoistable.operands r opts cfg path (f.node .ArrowFormalParameters)) :
    inputs r opts cfg path (f.node .ArrowFormalParameters) := by
  cases layout with
  | parens _ unique _ =>
    cases unique with
    | unique params =>
      have layer := StatementAudit.Hoistable.nested (cfg := cfg) seen (i := 1) rfl (by intro b rest; cases b <;> rfl)
      have arg := StatementAudit.Hoistable.nested (cfg := cfg) layer (i := 0) rfl (by intro b rest; cases b <;> rfl)
      exact ⟨trivial,⟨StatementAudit.Hoistable.for_layout ok mod params (by decide) arg names more.2.1.1,trivial⟩,
        trivial,trivial⟩

theorem names (checked : checkFunction cfg x = .ok ()) (form : Shape k x head params body) :
    Pass (boundNames head) := by
  rw [form.static,sequence_ok] at checked
  have h := checked.1
  unfold checkParameters at h
  cases eq : boundNames head with
  | ok => exact ⟨_,rfl⟩
  | error =>
    rw [eq] at h
    cases d : hasUseStrictDirective body <;> cases s : SourceCode.simpleParameters head <;> rw [d,s] at h <;> contradiction

private theorem located {outer pending : Bool}
    (found : occurrence n addr = some x) (query : atPath outer n addr pending = some strict)
    (form : Shape k x head params body) :
    ∃ p, occurrence n (addr ++ p) = some params ∧
      ∀ rest, atPath outer n (addr ++ p ++ rest) pending =
        atPath (strict || hasUseStrictDirective body) params rest := by
  induction addr generalizing n outer pending with
  | cons i more ih =>
    cases pos : n.children[i]? <;> simp only [occurrence,pos,Bind.bind,Option.bind] at found
    · contradiction
    simp only [atPath,pos,Bind.bind,Option.bind] at query
    obtain ⟨p,h,tail⟩ := ih found query
    exact ⟨p,by simpa only [List.cons_append,occurrence,pos,Bind.bind,Option.bind] using h,
      by simpa only [List.cons_append,atPath,pos,Bind.bind,Option.bind] using tail⟩
  | nil =>
    cases found
    cases query
    have frm := form.bodyForm
    cases form
    case' ordinary => refine ⟨[0],rfl,?_⟩
    case' direct => refine ⟨[1],rfl,?_⟩
    case' covered => refine ⟨[0,1],rfl,?_⟩
    all_goals intro rest; cases frm <;> cases pending <;> cases outer <;> try rfl
    all_goals
      simp only [List.nil_append,List.cons_append,atPath,Node.children,List.getElem?_cons_zero,
        List.getElem?_cons_succ,Bind.bind,Option.bind]
      congr 1
      all_goals apply Bool.eq_iff_iff.mpr; simp [mode,Frame.node,bodyGoal,
        Node.symbol,childStrict,entersStrictFunction,pendingArrow,Node.children,functionCode,
        Contains.ordinaryOrGenerator,isBody]

/-- The general parameter compiler now requires only patterns and
initializers. Ordinary identifiers, including those in trailing rest
parameters, use their occurrence and mode in the accepted Script. -/
theorem header (ok : Accepted .script (sourceFeatures r opts) src n)
    (found : occurrence n addr = some x)
    (query : atPath (scriptIsStrict n) n addr = some cfg.strict)
    (mod : cfg.moduleGoal = false) (checked : checkFunction cfg x = .ok ())
    (form : Shape k x head params body)
    (more : StatementAudit.Hoistable.operands r opts (inner cfg body) (0::path) head) :
    inputs r opts (inner cfg body) (0::path) head := by
  have bound := names checked form
  obtain ⟨pos,p,seen⟩ := located found query form
  have paramsAt : StatementAudit.Hoistable.Seen n params (inner cfg body).strict :=
    ⟨addr ++ pos,p,fun rest => (seen rest).trans (by rw [Bool.or_comm]; rfl)⟩
  have off : (inner cfg body).moduleGoal = false := mod
  cases form with
  | ordinary list _ _ _ =>
    cases list with
    | arrow formals =>
      have pass := StatementAudit.Hoistable.nested (cfg := inner cfg body)
        paramsAt (i := 0) rfl (by intro b rest; cases b <;> rfl)
      exact ⟨formal ok off formals pass bound more.1,trivial⟩
    | direct id =>
      have pass := StatementAudit.Hoistable.nested (cfg := inner cfg body)
        paramsAt (i := 0) rfl (by intro b rest; cases b <;> rfl)
      exact ⟨StatementAudit.Hoistable.identifier ok pass off bound,trivial⟩
  | direct list _ _ _ _ =>
    cases list with
    | asyncId id =>
      have pass := StatementAudit.Hoistable.nested (cfg := inner cfg body)
        paramsAt (i := 0) rfl (by intro b rest; cases b <;> rfl)
      exact ⟨StatementAudit.Hoistable.identifier ok pass off bound,trivial⟩
  | covered formals _ _ _ _ =>
    exact ⟨trivial,formal ok off formals paramsAt bound more.2.1,trivial⟩

end Ecma262.Runtime.ExpressionCoverage.Arrow
