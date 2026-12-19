module

public import Ecma262.Runtime.StatementAudit.ForLoops.Assemble

@[expose] public section

namespace Ecma262.Runtime.StatementAudit.ForLoops
open Grammar SourceCode ScriptSyntax LoopAudit
open ForOfAudit (Mode Lhs)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {c cfg : Config} {ts us : Grammar.Stream}
  {ρ σ : Env} {xs ys : List Node} {k nt : NT} {x y n : Node} {s : Site}
  {path : List Nat} {ps : List Piece} {p : Piece} {ss : List Slot} {legacy : Bool}

open Declarations
open ForOfAudit (slots parts compile_standard)

inductive Opening : Mode → List Node → Prop
  | keys (a : spelling lp = [40]) : Opening .keys [.terminal lp]
  | values (a : spelling lp = [40]) : Opening .values [.terminal lp]
  | asynchronous (a : spelling aw = [97,119,97,105,116]) (b : spelling lp = [40]) :
      Opening .asyncValues [.terminal aw,.terminal lp]

theorem opening {mode : Mode}
    (all : Items r opts cfg false (mode.opening.map Slot.word ++ ss) xs ps) :
    ∃ first ys qs, xs = first ++ ys ∧ ps = mode.opening.map Piece.word ++ qs ∧
      Opening mode first ∧ Items r opts cfg false ss ys qs := by
  cases mode
  · obtain ⟨_,_,_,rfl,rfl,w,tail⟩ := Items.word all
    exact ⟨_,_,_,rfl,rfl,.keys w,tail⟩
  · obtain ⟨_,_,_,rfl,rfl,w,tail⟩ := Items.word all
    exact ⟨_,_,_,rfl,rfl,.values w,tail⟩
  · obtain ⟨_,_,_,rfl,rfl,w,mid⟩ := Items.word all
    obtain ⟨_,_,_,rfl,rfl,k,tail⟩ := mid.word
    exact ⟨_,_,_,rfl,rfl,.asynchronous w k,tail⟩

inductive Target (r : Realm) (opts : Options) (cfg : Config) : List Node → Lhs → List Node → Prop where
  | ref {z : Syntax.Expr}
      (classification : z.target = CallAudit.targetOf
        (assignmentTargetType cfg.strict (r.browser || opts.legacyCallTargets)
          (.production .LeftHandSideExpression t e ns))) :
      Target r opts cfg [.production .LeftHandSideExpression t e ns] (.ref z) []
  | assign : Target r opts cfg [.production .AssignmentPattern t e ns] (.assign pat) []
  | varName (names : boundNames (.production .ForBinding t e ns) = .ok [name]) :
      Target r opts cfg [.terminal v,.production .ForBinding t e ns] (.variable name)
        [.production .ForBinding t e ns]
  | varPattern {pat : IR.Pattern}
      (names : boundNames (.production .ForBinding t e ns) = .ok pat.names) :
      Target r opts cfg [.terminal v,.production .ForBinding t e ns] (.pattern pat)
        [.production .ForBinding t e ns]
  | decl {target : IR.ForTarget}
      (names : boundNames (.production .ForDeclaration t e ns) = .ok target.names) :
      Target r opts cfg [.production .ForDeclaration t e ns] (.declaration target) []

theorem target {form : ForOfAudit.Origin}
    (all : Items r opts cfg false (form.slots ++ ss) xs ps) :
    ∃ first lhs vs ys qs, xs = first ++ ys ∧ ps = lhs.parts ++ qs ∧
      Target r opts cfg first lhs vs ∧ Items r opts cfg false ss ys qs := by
  cases form with
  | assignment =>
    cases all with
    | cons a tail =>
      cases a with
      | ref eq => exact ⟨_,_,_,_,_,rfl,rfl,.ref eq,tail⟩
      | assign => exact ⟨_,_,_,_,_,rfl,rfl,.assign,tail⟩
  | «variable» =>
    obtain ⟨_,_,_,rfl,rfl,_,more⟩ := Items.word all
    cases more with
    | cons a tail =>
      cases a with
      | varName eq => exact ⟨_,_,_,_,_,rfl,rfl,.varName eq,tail⟩
      | varPattern eq => exact ⟨_,_,_,_,_,rfl,rfl,.varPattern eq,tail⟩
  | lexical =>
    cases all with
    | cons a tail =>
      cases a with
      | decl eq => exact ⟨_,_,_,_,_,rfl,rfl,.decl eq,tail⟩

theorem rhs {mode : Mode}
    (all : Items r opts cfg false (.call mode.rhs :: ss) xs ps) :
    ∃ t e ns z ys qs, xs = .production mode.rhs t e ns :: ys ∧ ps = .expr z :: qs ∧
      Items r opts cfg false ss ys qs := by
  cases mode
  · exact Items.expr all
  · exact Items.rhs all
  · exact Items.rhs all

def enumerationTree (ts : Stream) (ρ : Env) (f : Stream) (first head : List Node)
    (op : Stream) (expr : Node) (rp : Stream) (body : Node) :=
  Node.production .ForInOfStatement ts ρ (.terminal f :: (first ++ (head ++
    [.terminal op,expr,.terminal rp,body])))

variable {mode : Mode} {form : ForOfAudit.Origin}

theorem enumerateParts (all : Items r opts cfg false (slots mode form) xs ps) :
    ∃ f first head lhs vs op u a zs z rp t e ns part,
      xs = .terminal f :: (first ++ (head ++ [.terminal op,.production mode.rhs u a zs,
        .terminal rp,.production .Statement t e ns])) ∧
      ps = parts mode lhs z part ∧ spelling f = [102,111,114] ∧ Opening mode first ∧
      Target r opts cfg head lhs vs ∧ spelling op = mode.operator ∧ spelling rp = [41] ∧
      varDeclaredNames (.production .Statement t e ns) = .ok (part.variables.flatMap IR.VarDecl.names) := by
  obtain ⟨_,_,_,rfl,rfl,f,more⟩ := Items.word all
  rw [List.append_assoc] at more
  obtain ⟨first,_,_,rfl,rfl,init,tail⟩ := opening more
  obtain ⟨head,_,_,_,_,rfl,rfl,target',last⟩ := target tail
  obtain ⟨_,_,_,rfl,rfl,op,expression⟩ := last.word
  obtain ⟨_,_,_,z,_,_,rfl,rfl,end'⟩ := rhs expression
  obtain ⟨_,_,_,rfl,rfl,rp,stmt⟩ := end'.word
  obtain ⟨_,_,_,_,rfl,rfl,body⟩ := stmt.body
  exact ⟨_,first,head,_,_,_,_,_,_,z,_,_,_,_,_,rfl,by simp [parts],f,init,target',op,rp,body⟩

variable {first head : List Node} {lhs : Lhs} {f op rp u : Grammar.Stream} {a : Env} {zs : List Node}
    {part : ScriptBody} {vs : List Node}

theorem Target.names (h : Target r opts cfg head lhs vs) :
    namesOf vs = .ok (lhs.vars.flatMap IR.VarDecl.names) := by
  cases h with
  | varName eq => exact one eq
  | varPattern eq =>
    simp only [Lhs.vars,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact one eq
  | _ => rfl

theorem enumerationScope (open' : Opening mode first) (target' : Target r opts cfg head lhs vs)
    (sc : scopes (.production .Statement us σ xs) = .ok st) :
    namesOnly (enumerationTree ts ρ f first head op (.production mode.rhs u a zs) rp
      (.production .Statement us σ xs)) (vs ++ st.normal.variables) := by
  unfold namesOnly
  cases target' with
  | ref | assign | decl =>
    all_goals cases open'
    all_goals
      change (do return Scopes.same {variables := (← scopes _).normal.variables} : Declarations.Result) = _
      rw [sc];rfl
  | varName | varPattern =>
    all_goals cases open'
    all_goals
      change (do return (Scopes.same {variables := [_]}).append (← (do
        return Scopes.same {variables := (← scopes _).normal.variables})) : Declarations.Result) = _
      rw [sc];rfl

theorem bareTarget (open' : Opening mode first) (kw : spelling f = [102,111,114])
    (sep : spelling op = mode.operator) (close : spelling rp = [41])
    (checked : Checked r opts cfg (enumerationTree ts ρ f first
      [.production .LeftHandSideExpression t env sub] op (.production mode.rhs u a zs) rp
      (.production .Statement us σ xs))) :
    isDestructuring (.production .LeftHandSideExpression t env sub) = false := by
  have no := checked.closed
  apply Bool.eq_false_iff.mpr
  intro isPattern
  cases open' <;>
    simp [enumerationTree,Supplemental.request,Supplemental.assignmentRequest,
      Supplemental.assignmentContext,Supplemental.forTarget,Supplemental.terminal,
      Node.symbol,Node.text,Node.span,Mode.rhs,Mode.operator, *] at no

theorem validTarget (open' : Opening mode first) (target' : Target r opts cfg head lhs vs)
    (kw : spelling f = [102,111,114]) (sep : spelling op = mode.operator) (close : spelling rp = [41])
    (body : varDeclaredNames (.production .Statement us σ xs) = .ok (part.variables.flatMap IR.VarDecl.names))
    (checked : Checked r opts cfg (enumerationTree ts ρ f first head op
      (.production mode.rhs u a zs) rp (.production .Statement us σ xs))) :
    lhs.invalid part = false := by
  cases target' with
  | ref classification =>
    have no := bareTarget open' kw sep close checked
    exact checked.reference (by simp) rfl no classification
  | decl names =>
    cases open' <;> exact checked.declaration rfl rfl rfl names body
  | _ => rfl

theorem standard (shape : xs.map position = (slots mode form).map some)
    (checked : Checked r opts cfg (.production .ForInOfStatement ts ρ xs))
    (ready : Each r opts cfg (isAnnex xs) xs path 0) :
    Supported r opts cfg (.production .ForInOfStatement ts ρ xs) path := by
  have no : isAnnex xs = false := by
    rw [annex shape]
    cases mode <;> cases form <;> rfl
  rw [no] at ready
  obtain ⟨_,pieces,items⟩ := compiled (.inr rfl) shape ready
  obtain ⟨f,first,head,lhs,vs,op,u,a,zs,z,rp,t,e,ns,part,rfl,rfl,kw,open',target',sep,close,body⟩ :=
    enumerateParts items
  obtain ⟨sc,done,names⟩ := fromBody body
  have clean := validTarget open' target' kw sep close body checked
  refine ⟨ForOfAudit.assembled cfg mode lhs z part,?_,⟨_,enumerationScope open' target' done,?_⟩,
    rfl,rfl,rfl,rfl⟩
  · rw [compile_standard checked.expr checked.valid pieces,clean];rfl
  · change namesOf _ = .ok ((lhs.vars ++ part.variables).flatMap IR.VarDecl.names)
    rw [List.flatMap_append]
    exact names_append target'.names names

end Ecma262.Runtime.StatementAudit.ForLoops
