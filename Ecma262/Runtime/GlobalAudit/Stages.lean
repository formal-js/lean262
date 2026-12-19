module

public import Ecma262.Runtime.GlobalAudit.Checks

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit

abbrev Sites := List Grammar.LegacyFunctions.Site

def finalStep (env : EnvId) (n : JSString) (_ : PUnit) : Program (ForInStep PUnit) := do
  createGlobalVarBinding (← globalRecord env) n false
  return .yield .unit

theorem finalStep_eq (env : EnvId) : finalStep env = eachStep (newVariable env) := by
  funext n u
  simp only [finalStep,eachStep,newVariable,Bind.bind,Program.bind_assoc]

def raw (env : EnvId) (ls : List LexicalName) (ds : List VarScoped) (sites : Sites) :
    Program Unit := do
  let (res,_) ← forIn ls (none,()) (lexicalStep env)
  if let some v := res then return v
  let (res,_) ← forIn (ds.flatMap VarScoped.names) (none,()) (existingStep env)
  if let some v := res then return v
  let (res,fs,ns) ← forIn ds.zipIdx.reverse (pack []) (functionStep env)
  if let some v := res then return v
  let (res,vs) ← forIn ds (none,[]) (variableStep env ns)
  if let some v := res then return v
  LegacyFunctions.globalInstantiation env (ns ++ vs) sites
  let _ ← forIn ls PUnit.unit (eachStep (newLexical env))
  let _ ← forIn fs PUnit.unit (installStep env ds)
  let _ ← forIn vs PUnit.unit (finalStep env)
  return ()

theorem raw_eq (env ls ds sites) : globalDeclarationInstantiation env ls ds sites =
    raw env ls ds sites := by
  unfold globalDeclarationInstantiation raw
  simp only [Bind.bind,pure]
  congr 1; funext a; rcases a with ⟨_|r,t⟩
  · dsimp only; congr 1; funext b; rcases b with ⟨_|r,t⟩
    · dsimp only; congr 1
      funext c; rcases c with ⟨_|r,fs,ns⟩
      · dsimp only; congr 1
        · congr 1; funext d s; cases d <;> try rfl
          simp only [variableStep,Bind.bind,pure]
          congr 1
          funext z; rcases z with ⟨_|v,ns⟩ <;> rfl
        · funext t; rcases t with ⟨_|r,vs⟩ <;> rfl
      · rfl
    · rfl
  · rfl

def stages (env : EnvId) (ls : List LexicalName) (ds : List VarScoped) (sites : Sites) :
    Program Unit := do
  let fs := winners ds
  let vs := requiredVars (names fs) ds
  visit (checkLexical env) ls
  visit (checkExisting env) (ds.flatMap VarScoped.names)
  visit (checkFunction env) fs.reverse
  visit (checkVariable env) vs
  LegacyFunctions.globalInstantiation env (names fs ++ vs.eraseDups) sites
  visit (newLexical env) ls
  visit (allocate env) fs
  visit (newVariable env) vs.eraseDups
  return ()

theorem stages_eq (env ls ds sites) :
    globalDeclarationInstantiation env ls ds sites = stages env ls ds sites := by
  rw [raw_eq]
  have installed := allocation env ds (winners ds) (fun _ h => h)
  simp only [raw,lexical,existing,functions,variables_checked,firsts,finalStep_eq,each,
    Bind.bind,pure,Program.bind_assoc,done_bind,stages]
  simp only [pack,installed,Program.bind_assoc,done_bind]

end Ecma262.Runtime.GlobalAudit
