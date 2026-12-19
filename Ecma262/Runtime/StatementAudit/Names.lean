module

public import Ecma262.Runtime.StatementAudit.Accepted

@[expose] public section

namespace Ecma262.Runtime.StatementAudit
open Grammar Declarations SourceCode ScriptSyntax LoopAudit

variable {c cfg : Config} {r : Realm} {opts : Options} {path : List Nat} {tail : Bool}
    {x y : Node} {sites : List Site} {s : Site} {part : ScriptBody} {parts : List ScriptBody}
    {ts us : Grammar.Stream} {ρ σ : Env}

def lexical (parts : List ScriptBody) := (parts.flatMap ScriptBody.lexical).map LexicalName.name
def variables (parts : List ScriptBody) := (parts.flatMap ScriptBody.variables).flatMap IR.VarDecl.names

def Matches (x : Node) (parts : List ScriptBody) : Prop :=
  ∃ sc, scopes x = .ok sc ∧
    namesOf sc.top.lexicalSources = .ok (lexical parts) ∧
    namesOf sc.top.variables = .ok (variables parts)

theorem names_append (left : namesOf a = .ok xs) (right : namesOf b = .ok ys) :
    namesOf (a ++ b) = .ok (xs ++ ys) := by
  simp only [namesOf,List.mapM_append,Bind.bind,Except.bind,pure,Except.pure] at *
  split at left <;> try contradiction
  split at right <;> try contradiction
  cases left; cases right
  simp_all

theorem Focus.production (p : Focus c nt x path tail s) :
    ∃ ts ρ xs, x = .production nt ts ρ xs := by
  cases p <;> exact ⟨_,_,_,rfl⟩

theorem Order.production (p : Order c x path tail sites) :
    ∃ ts ρ xs, x = .production .StatementList ts ρ xs := by
  cases p <;> exact ⟨_,_,_,rfl⟩

theorem Matches.first (one : Focus c .StatementListItem x path tail s) (ok : Matches x [part]) :
    Matches (.production .StatementList ts ρ [x]) [part] := by
  obtain ⟨_,_,_,rfl⟩ := one.production
  exact ok

theorem Matches.more (prior : Order c x a tail sites)
    (one : Focus c .StatementListItem y b u s)
    (left : Matches x parts) (right : Matches y [part]) :
    Matches (.production .StatementList ts ρ [x,y]) (parts ++ [part]) := by
  obtain ⟨_,_,_,rfl⟩ := prior.production
  obtain ⟨_,_,_,rfl⟩ := one.production
  obtain ⟨l,el,ll,vl⟩ := left
  obtain ⟨d,ed,ld,vd⟩ := right
  refine ⟨l.append d,?_,?_,?_⟩
  · change (do return (← scopes _).append (← scopes _) : Declarations.Result) = _
    rw [el,ed]; rfl
  · simpa only [Scopes.append,Scope.append,lexical,List.flatMap_append,List.map_append] using names_append ll ld
  · simpa only [Scopes.append,Scope.append,variables,List.flatMap_append] using names_append vl vd

theorem Matches.body (ord : Order c x path tail sites) (matched : Matches x parts) :
    lexicallyDeclaredNames (inner us σ x) = .ok (lexical parts) ∧
    varDeclaredNames (inner us σ x) = .ok (variables parts) := by
  obtain ⟨st,env,ns,rfl⟩ := ord.production
  obtain ⟨l,el,ll,vl⟩ := matched
  unfold lexicallyDeclaredNames varDeclaredNames
  have eq : scopes (inner us σ (.production .StatementList st env ns)) = .ok (Scopes.same l.top) := by
    change (do return Scopes.same (← scopes _).top : Declarations.Result) = _
    rw [el]; rfl
  rw [eq]
  exact ⟨ll,vl⟩

theorem Matches.valid (ord : Order c x path tail sites) (matched : Matches x parts)
    (ok : Accepted .script f src (tree ts us ρ σ x)) : (ScriptBody.list parts).namesValid = true := by
  have ⟨distinct,clear⟩ := nonconflicting ok (matched.body ord).1 (matched.body ord).2
  change (decide (lexical parts).Nodup && !(lexical parts).any (variables parts).contains) = true
  simp [distinct,clear]

end Ecma262.Runtime.StatementAudit
