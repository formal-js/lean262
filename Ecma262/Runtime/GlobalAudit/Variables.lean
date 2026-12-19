module

public import Ecma262.Runtime.GlobalAudit.Functions

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit

def push (xs : List JSString) (n : JSString) :=
  if xs.contains n then xs else xs ++ [n]

def collect (xs acc : List JSString) := xs.foldl push acc

theorem collected (xs acc : List JSString) (n : JSString) :
    n ∈ collect xs acc ↔ n ∈ acc ∨ n ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [collect]
  | cons x xs ih =>
    change n ∈ collect xs (push acc x) ↔ _
    rw [ih]
    by_cases mem : x ∈ acc
    · simp [push,mem]
      exact ⟨fun h => h.imp_right Or.inr,by
        rintro (a|rfl|b); exact .inl a; exact .inl mem; exact .inr b⟩
    · simp [push,mem,or_assoc]

theorem unique (xs acc : List JSString) (ok : acc.Nodup) :
    (collect xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact ok
  | cons x xs ih =>
    apply ih (push acc x)
    by_cases mem : x ∈ acc
    · simpa [push,mem] using ok
    · simp [push,mem,List.nodup_append,ok]
      exact fun _ _ h eq => mem (eq ▸ h)

theorem firsts (xs : List JSString) : collect xs [] = xs.eraseDups := by
  have extend (ys : List JSString) (n : JSString) :
      (ys ++ [n]).eraseDups = push ys.eraseDups n := by
    rw [List.eraseDups_append]
    by_cases mem : n ∈ ys <;> simp [push,List.removeAll,mem] <;> rfl
  suffices ∀ ys, collect xs ys.eraseDups = (ys ++ xs).eraseDups from this []
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    intro ys
    change collect xs (push ys.eraseDups x) = _
    rw [← extend, ih,List.append_assoc,List.singleton_append]

def bindingNames : VarScoped → List JSString
  | .binding ns => ns
  | .function .. => []

/-- Every occurrence has its own observable check. Suppression of
repeated names applies only to the later creation of bindings. -/
def requiredVars (fn : List JSString) (ds : List VarScoped) :=
  (ds.flatMap bindingNames).filter fun n => !fn.contains n

theorem required_iff (ds : List VarScoped) (n : JSString) :
    n ∈ requiredVars (names (winners ds)) ds ↔
      (∃ ns, VarScoped.binding ns ∈ ds ∧ n ∈ ns) ∧ ¬Has n ds.zipIdx := by
  simp only [requiredVars,List.mem_filter,List.mem_flatMap,Bool.not_eq_true',
    ← selected_names,← Bool.not_eq_true,List.contains_iff_mem,winners]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨(_|⟨f,make⟩),mem,yes⟩
    · exact ⟨_,mem,yes⟩
    contradiction
  · rintro ⟨ns,mem,yes⟩
    exact ⟨_,mem,yes⟩

def checkVariable (env : EnvId) (n : JSString) : Program Unit := do
  if ← canDeclareGlobalVar (← globalRecord env) n then return ()
  else return ← .raise .typeError

abbrev Vars := Option Unit × List JSString

def nameStep (env : EnvId) (fn : List JSString) (n : JSString) (s : Vars) :
    Program (ForInStep Vars) := do
  let xs := s.2
  if fn.contains n then return .yield (none,xs)
  unless ← canDeclareGlobalVar (← globalRecord env) n do
    return .done (some (← .raise .typeError),xs)
  if xs.contains n then return .yield (none,xs)
  return .yield (none,xs ++ [n])

def variableStep (env : EnvId) (fn : List JSString) (decl : VarScoped) (s : Vars) :
    Program (ForInStep Vars) := do
  if let .binding ns := decl then
    let (result,xs) ← forIn ns (none,s.2) (nameStep env fn)
    match result with
    | some u => return .done (some u,xs)
    | none => return .yield (none,xs)
  return .yield (none,s.2)

theorem push_checked (env : EnvId) (fn : List JSString) (n : JSString) (xs : List JSString)
    (missing : fn.contains n = false) :
    nameStep env fn n (none,xs) =
      (checkVariable env n).bind fun _ => .done (.yield (none,push xs n)) := by
  simp only [nameStep,push,checkVariable,missing,Bool.false_eq_true,ite_false,Bind.bind,pure,
    Program.bind_assoc,raise_bind]
  congr 1; funext g; congr 1; funext ok
  cases ok <;> cases eq : xs.contains n <;> rfl

theorem names_checked (env : EnvId) (fn ns xs : List JSString) :
    forIn ns (none,xs) (nameStep env fn) =
      let todo := ns.filter fun n => !fn.contains n
      (visit (checkVariable env) todo).bind fun _ => .done (none,collect todo xs) := by
  induction ns generalizing xs with
  | nil => rfl
  | cons n ns ih =>
    cases mem : fn.contains n
    · simp only [List.forIn_cons,push_checked _ _ _ _ mem,Bind.bind,
        Program.bind_assoc,done_bind,List.filter_cons,mem,Bool.not_false,ite_true,visit,ih]
      rfl
    · have skip : nameStep env fn n (none,xs) = .done (.yield (none,xs)) := by
        simp only [nameStep,mem,ite_true]; rfl
      simp only [List.forIn_cons,skip,Bind.bind,done_bind,List.filter_cons,
        mem,Bool.not_true,Bool.false_eq_true,ite_false,ih]

theorem variables_checked (env : EnvId) (fn : List JSString) (ds : List VarScoped)
    (xs : List JSString) :
    forIn ds (none,xs) (variableStep env fn) =
      (visit (checkVariable env) (requiredVars fn ds)).bind fun _ =>
        .done (none,collect (requiredVars fn ds) xs) := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | function n inst =>
      have skip : variableStep env fn (.function n inst) (none,xs) = .done (.yield (none,xs)) := rfl
      simp only [List.forIn_cons,skip,Bind.bind,done_bind,ih]
      rfl
    | binding ns =>
      have action : variableStep env fn (.binding ns) (none,xs) =
          let chosen := ns.filter fun n => !fn.contains n
          (visit (checkVariable env) chosen).bind fun _ => .done (.yield (none,collect chosen xs)) := by
        simp only [variableStep,names_checked,Bind.bind,Program.bind_assoc,done_bind]
        rfl
      simp only [List.forIn_cons,action,Bind.bind,Program.bind_assoc,done_bind,ih,requiredVars,
        List.flatMap_cons,bindingNames,List.filter_append,visit_append,collect,List.foldl_append]

end Ecma262.Runtime.GlobalAudit
