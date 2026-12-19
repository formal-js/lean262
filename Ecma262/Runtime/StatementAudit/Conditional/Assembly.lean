module

public import Ecma262.Runtime.StatementAudit.Conditional.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StatementAudit.Conditional
open Grammar ScriptSyntax LoopAudit SourceCode Declarations

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r : Realm} {opts : Options} {cfg : Config} {n y x : Node} {s : Site}
    {ts us kw op cl sep : Grammar.Stream} {ρ σ : Env} {xs ys : List Node} {path : List Nat}
    {a b : Node} {yes no : ScriptBody} {test : Syntax.Expr}

def TestReady (r : Realm) (opts : Options) (n : Node) (s : Site) : Prop :=
  ∀ ts ρ xs, Visit r n s 2 (.production .Expression ts ρ xs) →
    ∃ e, compile r opts (.production .Expression ts ρ xs) (2::s.path)
      (config r (base r) n) false = .ok (.expr e)

def Branches (r : Realm) (opts : Options) (n : Node) (s : Site) : Prop :=
  ∀ i, i = 4 ∨ i = 6 → ∀ x, Arm x → Visit r n s i x →
    ∃ part vs, Done r opts (config r (base r) n) x (i::s.path) part vs

theorem visitArm (req : Target r n s)
    (leaf : s.tree = .production .IfStatement ts ρ xs)
    (arm : Arm x) (index : xs[i]? = some x) : Visit r n s i x := by
  cases arm <;> exact visit req leaf index

/-- Common leaf result for top-level and nested conditionals. -/
def Result (r : Realm) (opts : Options) (cfg : Config) (s : Site) : Prop :=
  ∃ vs, namesOnly s.tree vs ∧ ∃ part : ScriptBody,
    compile r opts s.tree s.path cfg false = .ok (.body part) ∧
    namesOf vs = .ok (part.variables.flatMap IR.VarDecl.names) ∧ part.lexical = [] ∧
    part.freeBreak = false ∧ part.freeContinue = false ∧ part.usingDecl = false

private theorem finishOne
    (leaf : s.tree = .production .IfStatement ts ρ
      (one kw op (.production .Expression us σ ys) cl a))
    (valid : accepted r opts cfg s.tree = .ok ())
    (good : compile r opts (.production .Expression us σ ys) (2::s.path) cfg false = .ok (.expr test))
    (left : Done r opts cfg a (4::s.path) yes vs) : Result r opts cfg s := by
  rw [leaf] at valid
  refine ⟨vs,?_,yes.nested (.ifThen test.code yes.code),
    ?_,left.names,rfl,?_,?_,rfl⟩
  · rw [leaf]; exact namesOne left
  · rw [leaf]; exact compileOne valid good left.value
  · simp [ScriptBody.nested,left.noBreak]
  · simp [ScriptBody.nested,left.noContinue]

private theorem finishTwo
    (leaf : s.tree = .production .IfStatement ts ρ
      (two kw op (.production .Expression us σ ys) cl a sep b))
    (valid : accepted r opts cfg s.tree = .ok ())
    (good : compile r opts (.production .Expression us σ ys) (2::s.path) cfg false = .ok (.expr test))
    (left : Done r opts cfg a (4::s.path) yes vs)
    (right : Done r opts cfg b (6::s.path) no ws) : Result r opts cfg s := by
  rw [leaf] at valid
  have result := flags left right (.ifElse test.code yes.code no.code)
  refine ⟨vs ++ ws,?_,
    (ScriptBody.list [yes,no]).nested (.ifElse test.code yes.code no.code),
    ?_,result.1,rfl,result.2.1,result.2.2,rfl⟩
  · rw [leaf];exact namesTwo left right
  · rw [leaf];exact compileTwo valid good left.value right.value

theorem assemble (ok : Accepted .script (sourceFeatures r opts) src n)
    (req : Target r n s) (test : TestReady r opts n s)
    (branches : Branches r opts n s) : Result r opts (config r (base r) n) s := by
  obtain ⟨_,_,_,leaf⟩ := req.production
  have valid := checked ok req
  cases form (layout req leaf) with
  | one yes =>
    obtain ⟨_,e⟩ := test _ _ _ (visit req leaf rfl)
    obtain ⟨_,_,left⟩ := branches 4 (.inl rfl) _ yes (visitArm req leaf yes rfl)
    exact finishOne leaf valid e left
  | two yes no =>
    obtain ⟨_,e⟩ := test _ _ _ (visit req leaf rfl)
    obtain ⟨_,_,left⟩ := branches 4 (.inl rfl) _ yes (visitArm req leaf yes rfl)
    obtain ⟨_,_,right⟩ := branches 6 (.inr rfl) _ no (visitArm req leaf no rfl)
    exact finishTwo leaf valid e left right

theorem local_of_result (req : Request r n y s .IfStatement) (got : Result r opts cfg s) :
    Local r opts cfg y s := by
  obtain ⟨_,names,part,done,eq,noLex,br,ct,u⟩ := got
  exact req.of_vars (by decide) names part done eq noLex br ct u

end Ecma262.Runtime.StatementAudit.Conditional
