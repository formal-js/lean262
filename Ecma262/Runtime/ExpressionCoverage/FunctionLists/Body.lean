module

public import Ecma262.Runtime.ExpressionCoverage.FunctionLists.Supply
public import Ecma262.Runtime.ExpressionCoverage.Directive.Body

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.FunctionLists
open Grammar ScriptSyntax LoopAudit FunctionBody Declarations
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {ctx : Context} {test : Node → Bool} {root x : Node}
  {k : NT} {ts us : Grammar.Stream} {ρ σ : Env} {xs : List Node}
  {path : List Nat} {tail : Bool} {ps : List ScriptBody}

def ordinary (test : Node → Bool) : Node → Bool
  | .production .FunctionBody _ _ [.production .FunctionStatementList _ _ []] => true
  | .production .FunctionBody _ _ [.production .FunctionStatementList _ _ [x]] => items test x
  | _ => false

def body (test : Node → Bool) : Node → Bool
  | .production .GeneratorBody _ _ [code]
  | .production .AsyncFunctionBody _ _ [code]
  | .production .AsyncGeneratorBody _ _ [code] => ordinary test code
  | code => ordinary test code

def Complete (ctx : Context) (x : Node) (path : List Nat) (tail : Bool) :=
  ∃ p : ScriptBody, compile ctx.realm ctx.opts x path ctx.cfg tail = .ok (.body p) ∧
    lexicallyDeclaredNames x = .ok (p.lexical.map LexicalName.name) ∧
    varDeclaredNames x = .ok (p.variables.flatMap IR.VarDecl.names) ∧
    p.freeBreak = false ∧ p.freeContinue = false

theorem assembled (ok : Result ctx x (0::0::path) tail ps) :
    Complete ctx (Series.body ts ρ us σ x) path tail := by
  refine ⟨ScriptBody.list ps,?_,?_,?_,ok.noBreak,ok.noContinue⟩
  · refine pass .fn (pass .statements ?_)
    simpa only [show ∀ x : Node, Tail.child .FunctionBody [x] 0 = true from fun _ => rfl,
      show ∀ x : Node, Tail.child .FunctionStatementList [x] 0 = true from fun _ => rfl,
      Bool.and_true,Bool.true_and] using ok.run
  all_goals
    obtain ⟨t,e,cs,rfl⟩ := ok.shape
    obtain ⟨l,eq,lex,vars⟩ := ok.matched
    have full : scopes (Series.body ts ρ us σ (.production .StatementList t e cs)) =
        .ok (Scopes.same l.top) := by
      change (do return Scopes.same (← scopes _).top : Declarations.Result) = _
      rw [eq]; rfl
    simp only [lexicallyDeclaredNames,varDeclaredNames,full]
    first | exact lex | exact vars

private theorem list_shape (yes : items test x = true) :
    ∃ span env cs, x = .production .StatementList span env cs := by
  fun_induction items test x <;> first | contradiction | exact ⟨_,_,_,rfl⟩

theorem direct_body (s : Supplied ctx test root) (loc : Within root x)
    (p : Input ctx .FunctionBody x) (yes : ordinary test x = true)
    (path : List Nat) (tail : Bool) : Complete ctx x path tail := by
  unfold ordinary at yes
  split at yes
  · exact ⟨{code := .empty},rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,rfl⟩ := list_shape yes
    have inner := sub (sub p (by decide) (.head _)) (by decide) (.head _)
    obtain ⟨_,compiled⟩ := compile_list s yes
      ((loc.child (.head _)).position.child (.head _)).position inner.valid
      (0::0::path) tail
    exact assembled compiled
  · contradiction


private theorem prod (yes : ordinary test x = true) : ∃ t e cs,
    x = .production .FunctionBody t e cs := by
  unfold ordinary at yes
  split at yes <;> first | contradiction | exact ⟨_,_,_,rfl⟩

private theorem unwrap (m : k ∈ wrappers) (yes : body test (.production k ts ρ xs) = true) :
    ∃ t e cs, xs = [.production .FunctionBody t e cs] ∧
      ordinary test (.production .FunctionBody t e cs) = true := by
  have one : ∃ y, xs = [y] ∧ ordinary test y = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> rcases xs with _|⟨x,_|⟨z,zs⟩⟩ <;>
      first | contradiction | exact ⟨_,rfl,yes⟩
  obtain ⟨_,rfl,ok⟩ := one
  obtain ⟨_,_,_,rfl⟩ := prod ok
  exact ⟨_,_,_,rfl,ok⟩

theorem compile_body (s : Supplied ctx test root) (loc : Within root x)
    (p : Input ctx k x) (kind : k ∈ kinds) (yes : body test x = true)
    (path : List Nat) (tail : Bool) : Complete ctx x path tail := by
  obtain ⟨t,e,cs,rfl⟩ := p.shape
  change k ∈ .FunctionBody :: wrappers at kind
  rcases List.mem_cons.mp kind with rfl|m
  · exact direct_body s loc p yes path tail
  · obtain ⟨_,_,_,rfl,ok⟩ := unwrap m yes
    have inner := sub p (List.mem_append_right _ m) (.head _)
    obtain ⟨program,code,lex,vars,brk,cont⟩ := direct_body s
      (loc.child (.head _)).position inner ok (0::path) false
    refine ⟨program,compile_wrapper m code,?_,?_,brk,cont⟩
    all_goals
      simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> first | exact lex | exact vars

theorem old (yes : Directive.body x = true) : body direct x = true := by
  have keep {y : Node} (ok : Directive.ordinaryBody y = true) : ordinary direct y = true := by
    unfold Directive.ordinaryBody at ok
    split at ok
    · rfl
    · exact contains_old ok
    · contradiction
  unfold Directive.body at yes
  split at yes <;> first | exact keep yes | skip
  obtain ⟨_,_,_,rfl⟩ := prod (keep yes)
  exact keep yes

end Ecma262.Runtime.ExpressionCoverage.FunctionLists
