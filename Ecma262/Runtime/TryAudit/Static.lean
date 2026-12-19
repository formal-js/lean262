module

public import Ecma262.Runtime.TryAudit.Compiler

@[expose] public section

namespace Ecma262.Runtime.TryAudit
open Grammar ScriptSyntax
open LoopAudit (pieces compile accepted)
open StatementErrors (checkCatch direct)

variable {r : Realm} {opts : Options} {cfg : Config} {path : List Nat} {tail : Bool}
    {ts pt bt : Grammar.Stream} {ρ π β : Env} {params items : List Node}
    {kw lp rp : Node} {names locals vars : List JSString} {s : ScriptBody} {p : Parameter}

def catchNode (ts : Grammar.Stream) (ρ : Env) (kw lp param rp body : Node) : Node :=
  .production .Catch ts ρ [kw,lp,param,rp,body]

theorem bare_accepted :
    accepted r opts cfg (.production .Catch ts ρ [kw,.production .Block bt β items]) = .ok () :=
  rfl

/-- The source-level check, independently of the compiler's cross-check
of the translated declaration lists. All lists are the actual SDOs on
the parameter and block productions. -/
theorem early (legacy : Bool)
    (bound : boundNames (.production .CatchParameter pt π params) = .ok names)
    (lexical : lexicallyDeclaredNames (.production .Block bt β items) = .ok locals)
    (variables : varDeclaredNames (.production .Block bt β items) = .ok vars) :
    checkCatch legacy (catchNode ts ρ kw lp (.production .CatchParameter pt π params)
      rp (.production .Block bt β items)) =
      if allowed legacy (direct (.production .CatchParameter pt π params) .BindingIdentifier).isSome
        names locals vars then .ok () else .error .syntaxError := by
  have clear (xs : List JSString) : (∀ n ∈ names, n ∉ xs) ↔
      ¬ (names.any xs.contains = true) := by simp
  simp only [catchNode,checkCatch,bound,Bind.bind,Except.bind,lexical,variables,allowed,clear]
  by_cases dist : names.Nodup
  · cases names.any locals.contains <;> cases names.any vars.contains <;> cases legacy <;>
      cases (direct (.production .CatchParameter pt π params) .BindingIdentifier).isSome <;>
      simp [dist] <;> rfl
  · simp only [dist,ite_false,false_and]; rfl

/-- When the child code represents the same name lists and parameter
form as the source, both error checks (before and after child translation)
agree for every host policy. -/
theorem catch_checked
    (bound : boundNames (.production .CatchParameter pt π params) = .ok p.binding.names)
    (form : (direct (.production .CatchParameter pt π params) .BindingIdentifier).isSome = p.simple)
    (lexical : lexicallyDeclaredNames (.production .Block bt β items) = .ok locals)
    (variables : varDeclaredNames (.production .Block bt β items) =
      .ok (s.variables.flatMap IR.VarDecl.names))
    (parts : pieces r opts .Catch
      [kw,lp,.production .CatchParameter pt π params,rp,.production .Block bt β items]
      path cfg tail = .ok (CatchParts (some p) s locals)) :
    compile r opts (catchNode ts ρ kw lp (.production .CatchParameter pt π params)
      rp (.production .Block bt β items)) path cfg tail = parameterized opts r p s locals := by
  have check := early (ts := ts) (ρ := ρ) (kw := kw) (lp := lp) (rp := rp)
    (r.browser || opts.legacyCatchVar) bound lexical variables
  rw [form] at check
  unfold catchNode
  split at check
  · exact compile_catch check parts
  · rw [compile_catch_error check]
    exact (ite_eq_right (by assumption)).symm

theorem simple_exemption (n : JSString) (free : n ∉ locals) :
    allowed true true [n] locals vars := by simp [allowed,free]

theorem pattern_conflict (conflict : ∃ n ∈ names, n ∈ vars) :
    ¬ allowed legacy false names locals vars := by
  obtain ⟨n,mem,bound⟩ := conflict
  rintro ⟨_,_,(bad|free)⟩
  · simp at bad
  · exact free n mem bound

end Ecma262.Runtime.TryAudit
