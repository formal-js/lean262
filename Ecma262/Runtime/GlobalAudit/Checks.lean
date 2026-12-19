module

public import Ecma262.Runtime.GlobalAudit.Variables

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit

def checkLexical (env : EnvId) (binding : LexicalName) : Program Unit := do
  let g ← globalRecord env
  if hasLexicalDeclaration g binding.name then return ← .raise .syntaxError
  if ← hasRestrictedGlobalProperty g binding.name then return ← .raise .syntaxError

def checkExisting (env : EnvId) (name : JSString) : Program Unit := do
  if hasLexicalDeclaration (← globalRecord env) name then return ← .raise .syntaxError

def newLexical (env : EnvId) (b : LexicalName) : Program Unit :=
  createBinding env b.name (if b.constant then .immutableBinding true else .mutableBinding false)

def newVariable (env : EnvId) (n : JSString) : Program Unit := do
  createGlobalVarBinding (← globalRecord env) n false

abbrev Early := Option Unit × Unit

def lexicalStep (env : EnvId) (binding : LexicalName) (_ : Early) :
    Program (ForInStep Early) := do
  let g ← globalRecord env
  if hasLexicalDeclaration g binding.name then return .done (some (← .raise .syntaxError),())
  if ← hasRestrictedGlobalProperty g binding.name then return .done (some (← .raise .syntaxError),())
  return .yield (none,())

def existingStep (env : EnvId) (n : JSString) (_ : Early) : Program (ForInStep Early) := do
  if hasLexicalDeclaration (← globalRecord env) n then return .done (some (← .raise .syntaxError),())
  return .yield (none,())

theorem early (act : α → Program Unit) (step : α → Early → Program (ForInStep Early))
    (each : ∀ x, step x (none,()) = (act x).bind fun _ => .done (.yield (none,()))) (xs : List α) :
    forIn xs (none,()) step = (visit act xs).bind fun _ => .done (none,()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,each,Bind.bind,visit,Program.bind_assoc,done_bind,ih]

theorem lexical (env : EnvId) (ls : List LexicalName) :
    forIn ls (none,()) (lexicalStep env) =
      (visit (checkLexical env) ls).bind fun _ => .done (none,()) := by
  apply early
  intro x
  simp only [lexicalStep,checkLexical,Bind.bind,pure,Program.bind_assoc,raise_bind]
  congr 1; funext g
  split
  · rfl
  · rw [Program.bind_assoc]
    congr 1; funext restricted; cases restricted <;> rfl

theorem existing (env : EnvId) (ns : List JSString) :
    forIn ns (none,()) (existingStep env) =
      (visit (checkExisting env) ns).bind fun _ => .done (none,()) := by
  apply early
  intro x
  simp only [existingStep,checkExisting,Bind.bind,pure,Program.bind_assoc,raise_bind]
  congr 1; funext g; split <;> rfl

def eachStep (act : α → Program Unit) (x : α) (_ : PUnit) :
    Program (ForInStep PUnit) := do
  act x
  return .yield .unit

theorem each (act : α → Program Unit) (xs : List α) :
    forIn xs PUnit.unit (eachStep act) =
      (visit act xs).bind fun _ => .done .unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,eachStep,Bind.bind,pure,Program.bind_assoc,done_bind,visit] at ih ⊢
    rw [ih]

end Ecma262.Runtime.GlobalAudit
