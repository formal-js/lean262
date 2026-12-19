module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks.Elements

@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
open StatementAudit.Blocks (Normal lex vars result legacy lower outward innerNames)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {ctx : Context} {root x y : Node} {ts us vs ws a b : Grammar.Stream}
  {ρ σ τ υ : Env} {xs ys : List Node} {path : List Nat} {tail : Bool}
  {r : Realm} {opts : Options} {cfg : Config} {ps : List ScriptBody} {p : ScriptBody}


/-- The non-legacy early error check is sufficient for blocks in either
mode. Duplicate hoistable functions are outside this family. -/
def distinct (x : Node) : Bool :=
  match LegacyFunctions.validBlock x false with
  | .ok true => true
  | _ => false

theorem valid_modes (yes : distinct x = true) (web : Bool) :
    LegacyFunctions.validBlock x web = .ok true := by
  unfold distinct at yes
  split at yes <;> try contradiction
  rename_i checked
  unfold LegacyFunctions.validBlock at checked ⊢
  cases lex : lexicallyDeclaredNames x <;> rw [lex] at checked <;> try contradiction
  cases vars : varDeclaredNames x <;>
    simp only [vars,Bind.bind,Except.bind] at checked ⊢ <;> try contradiction
  split at checked
  · cases checked
  rename_i h
  rw [ite_eq_right h]
  split at checked
  · rename_i hn; rw [ite_eq_left hn]; rfl
  · cases checked

/-- The statement check explicitly includes the module goal. The lowering
pass already sets strict mode for that goal. -/
def mode (r : Realm) (cfg : Config) :=
  !(cfg.strict || cfg.moduleGoal) && (cfg.annexB || r.browser)

def Authorized (r : Realm) (cfg : Config) (x : Node) :=
  LegacyFunctions.validBlock x (mode r cfg) = .ok true

theorem distinct_authorized (yes : distinct x = true) : Authorized r cfg x := valid_modes yes _

theorem Authorized.runtime (yes : Authorized r cfg x) :
    LegacyFunctions.validBlock x (legacy r cfg) = .ok true := by
  cases e : mode r cfg
  · apply valid_modes
    unfold Authorized at yes
    unfold distinct
    rw [e] at yes
    rw [yes]
  · have on : legacy r cfg = true := by
      simp [legacy,mode] at e ⊢ <;> grind
    unfold Authorized at yes
    rw [e] at yes; rw [on]; exact yes

theorem Authorized.accepted_node {k : NT} (yes : Authorized r cfg (.production k ts ρ xs))
    (kind : k = .Block ∨ k = .CaseBlock) :
    accepted r opts cfg (.production k ts ρ xs) = .ok () := by
  unfold Authorized mode at yes
  rcases kind with rfl|rfl <;>
    simp only [accepted,validStatementNode,Node.symbol,Bool.or_comm cfg.moduleGoal,yes] <;> rfl

theorem of_site {k : NT} {q : Bool} (kind : k = .Block ∨ k = .CaseBlock)
    (ok : accepted r opts {cfg with strict := q} (.production k ts ρ xs) = .ok ())
    (lower : q = false → cfg.strict = false) :
    Authorized r cfg (.production k ts ρ xs) := by
  have seen : Authorized r {cfg with strict := q} (.production k ts ρ xs) := by
    unfold Authorized mode
    rcases kind with rfl|rfl <;>
      simp only [accepted,validStatementNode,Node.symbol,Bool.or_comm cfg.moduleGoal] at ok
    all_goals
      cases e : LegacyFunctions.validBlock _ (!(q || cfg.moduleGoal) && (cfg.annexB || r.browser)) <;>
        rw [e] at ok
      · contradiction
      · rename_i result
        cases result <;> first | contradiction | rfl
  cases q
  · rw [← lower rfl] at seen
    exact seen
  · apply distinct_authorized
    unfold Authorized mode at seen
    simp only [Bool.true_or,Bool.not_true,Bool.and_false,Bool.false_and] at seen
    unfold distinct
    rw [seen]

theorem licensedBlock (yes : Authorized r cfg (.production .Block ts ρ xs))
    (names : Normal (.production .Block ts ρ xs) ps)
    (input : pieces r opts .Block xs path cfg tail = .ok ls)
    (children : (ls = [.word l,.word u] ∧ ps = []) ∨ ls = [.word l,.items ps,.word u]) :
    compile r opts (.production .Block ts ρ xs) path cfg tail =
      .ok (.block (result (legacy r cfg) ps) (lex ps)) := by
  have checked := yes.accepted_node (opts := opts) (by decide)
  have valid := yes.runtime
  have done := lower valid names
  unfold accepted at checked
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; rw [checked]; whnf; arg 2
    change pieces r opts .Block xs path cfg tail
    rw [input]
  rcases children with ⟨rfl,rfl⟩|rfl
  · change checkBlockNode (.production .Block ts ρ xs) (legacy r cfg) (ScriptSyntax.block (legacy r cfg) []) = _
    unfold checkBlockNode
    rw [valid]
    exact done
  · change checkBlockNode (.production .Block ts ρ xs) (legacy r cfg) (ScriptSyntax.block (legacy r cfg) ps) = _
    unfold checkBlockNode
    rw [valid]
    exact done

theorem block (yes : distinct (.production .Block ts ρ xs) = true)
    (names : Normal (.production .Block ts ρ xs) ps)
    (input : pieces r opts .Block xs path cfg tail = .ok ls)
    (children : (ls = [.word l,.word u] ∧ ps = []) ∨ ls = [.word l,.items ps,.word u]) :
    compile r opts (.production .Block ts ρ xs) path cfg tail =
      .ok (.block (result (legacy r cfg) ps) (lex ps)) := by
  exact licensedBlock (distinct_authorized yes) names input children

theorem enclose (done : compile r opts x (0::path) cfg tail = .ok (.block p ns)) :
    compile r opts (.production .BlockStatement ts ρ [x]) path cfg tail = .ok (.body p) := by
  have children : pieces r opts .BlockStatement [x] path cfg tail = .ok [.block p ns] := by
    unfold compile at done
    simp only [pieces,Node.foldChildren,List.zipIdx_cons,List.zipIdx_nil,List.mapM_cons,
      List.mapM_nil,show Tail.child .BlockStatement [x] 0 = true from rfl,Bool.and_true,Bool.true_and,done]
    rfl
  conv =>
    lhs; unfold compile; rw [Node.fold]; delta compileNode; whnf; arg 2
    change pieces r opts .BlockStatement [x] path cfg tail
    rw [children]
  rfl

end Ecma262.Runtime.ExpressionCoverage.FunctionLists.Blocks
