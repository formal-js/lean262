module

public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Support
public import Ecma262.Runtime.ExpressionCoverage.FunctionBody.Series.Arrow

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ExpressionCoverage.Directive
open Grammar SourceCode FunctionBody

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ctx : Context} {k : NT} {x : Node} {ts : Grammar.Stream} {ρ : Env} {xs : List Node}

def ordinaryBody : Node → Bool
  | .production .FunctionBody _ _ [.production .FunctionStatementList _ _ []] => true
  | .production .FunctionBody _ _ [.production .FunctionStatementList _ _ [x]] => Series.items x
  | _ => false

/-- Inspect only the statement spine. The prologue, including a local
strict directive, remains in that spine and is compiled in source order. -/
def body : Node → Bool
  | .production .GeneratorBody _ _ [code]
  | .production .AsyncFunctionBody _ _ [code]
  | .production .AsyncGeneratorBody _ _ [code] => ordinaryBody code
  | code => ordinaryBody code

private theorem extend (h : ordinary x = true) : ordinaryBody x = true := by
  cases ordinary_iff.mp h with
  | empty => rfl
  | series test _ => exact test
  | bare | value =>
    change Series.items (.production .StatementList _ _ [_]) = true
    rw [Series.items]; rfl

private theorem restrict (yes : ordinaryBody x = true) (no : hasUseStrictDirective x = false) :
    ordinary x = true := by
  unfold ordinaryBody at yes
  split at yes
  · rfl
  · exact ordinary_iff.mpr (.series yes no)
  · contradiction

theorem old (h : FunctionBody.simple x = true) : body x = true := by
  unfold FunctionBody.simple at h
  split at h
  · exact extend h
  · exact extend h
  · exact extend h
  · have yes := extend h
    cases ordinary_iff.mp h <;> exact yes

theorem off (yes : body x = true) (no : hasUseStrictDirective x = false) :
    FunctionBody.simple x = true := by
  unfold body at yes
  split at yes
  · exact restrict yes no
  · exact restrict yes no
  · exact restrict yes no
  · have old := restrict yes no
    cases ordinary_iff.mp old <;> exact old

private theorem ordinary_checks (yes : ordinaryBody x = true) (cfg : Config) :
    checkScope x = .ok () ∧ validLabelsFor cfg x = true := by
  unfold ordinaryBody at yes
  split at yes
  · exact ⟨rfl,rfl⟩
  · exact Series.checks yes cfg
  · contradiction

private theorem production (yes : ordinaryBody x = true) :
    ∃ ts ρ xs, x = .production .FunctionBody ts ρ xs := by
  unfold ordinaryBody at yes
  split at yes <;> first | contradiction | exact ⟨_,_,_,rfl⟩

theorem checks (test : body x = true) (cfg : Config) :
    checkScope x = .ok () ∧ validLabelsFor cfg x = true := by
  unfold body at test
  split at test
  all_goals
    first
    | exact ordinary_checks test cfg
    | apply And.symm
      refine Series.forward ?_ ?_ (ordinary_checks test cfg)
      · obtain ⟨_,_,_,rfl⟩ := production test; rfl
      · intro check labels; exact Bool.or_false _

private theorem direct (p : Input ctx .FunctionBody x) (test : ordinaryBody x = true)
    (expr : Expressions ctx x) (path : List Nat) (tail : Bool) :
    ∃ program, Compiled ctx x path tail program := by
  unfold ordinaryBody at test
  split at test
  · exact ordinary_compiled p (ordinary_iff.mp rfl) expr path tail
  · rename_i ts ρ us σ y
    obtain ⟨runs,done⟩ := Series.compiled p test expr path tail
    obtain ⟨lex,vars,usingDecl,brk,cont,_⟩ := Series.list_fields runs
    have scopes := Series.scope (ts := ts) (ρ := ρ) (us := us) (σ := σ) test
    refine ⟨_,done,?_,?_,?_,?_,brk,cont,usingDecl,lex,vars⟩
    all_goals
      simp only [Series.body] at scopes
      simp only [lexicallyDeclaredNames,varDeclaredNames,topLevelLexicallyDeclaredNames,
        topLevelVarDeclaredNames,scopes,lex,vars]
      rfl
  · contradiction

private theorem unwrap (m : k ∈ wrappers) (test : body (.production k ts ρ xs) = true) :
    ∃ us σ ys, xs = [.production .FunctionBody us σ ys] ∧
      ordinaryBody (.production .FunctionBody us σ ys) = true := by
  have one : ∃ y, xs = [y] ∧ ordinaryBody y = true := by
    simp only [wrappers,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> rcases xs with _|⟨x,_|⟨z,zs⟩⟩ <;>
      first | contradiction | exact ⟨_,rfl,test⟩
  obtain ⟨y,rfl,h⟩ := one
  obtain ⟨_,_,_,rfl⟩ := production h
  exact ⟨_,_,_,rfl,h⟩

/-- The caller supplies expression translations in the body context,
whose strictness includes any local directive. The three additional
body wrappers suppress tail calls in the same way as the compiler. -/
theorem compiled (p : Input ctx k x) (kind : k ∈ kinds) (test : body x = true)
    (expr : Expressions ctx x) (path : List Nat) (tail : Bool) :
    ∃ program, Compiled ctx x path tail program := by
  obtain ⟨ts,ρ,xs,rfl⟩ := p.shape
  change k ∈ .FunctionBody :: wrappers at kind
  rcases List.mem_cons.mp kind with rfl|m
  · exact direct p test expr path tail
  · obtain ⟨us,σ,ys,rfl,h⟩ := unwrap m test
    have input := sub p (List.mem_append_right _ m) (.head _)
    have pos : Within (.production k ts ρ [.production .FunctionBody us σ ys])
        (.production .FunctionBody us σ ys) := ⟨[0],rfl⟩
    obtain ⟨_,done⟩ := direct input h
      (fun y below => expr y (pos.below below)) (0::path) false
    exact ⟨_,wrapped_compiled m done⟩

end Ecma262.Runtime.ExpressionCoverage.Directive
