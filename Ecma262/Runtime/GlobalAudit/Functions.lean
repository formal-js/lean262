module

public import Ecma262.Runtime.GlobalAudit.Plan

@[expose] public section

namespace Ecma262.Runtime.GlobalAudit

/-- Traversal is left-to-right and stops at the first abrupt completion,
including a trap on a host-supplied exotic global object. -/
def visit (act : α → Program Unit) : List α → Program Unit
  | [] => .done ()
  | x :: xs => (act x).bind fun _ => visit act xs

theorem done_bind (v : α) (k : α → Program β) : Program.bind (.done v) k = k v := Program.done_bind v k
theorem raise_bind (err : Fault) (k : α → Program β) :
    Program.bind (.raise err) k = .raise err := rfl

theorem visit_append (act : α → Program Unit) (xs ys : List α) :
    visit act (xs ++ ys) = (visit act xs).bind fun _ => visit act ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,visit,ih,Program.bind_assoc]

def checkFunction (env : EnvId) (f : Site) : Program Unit := do
  let g ← globalRecord env
  if ← canDeclareGlobalFunction g f.name then return ()
  else return ← .raise .typeError

abbrev State := Option Unit × List Nat × List JSString

def functionStep (env : EnvId) (row : Row) (s : State) : Program (ForInStep State) := do
  let (decl,i) := row
  let (fs,ns) := s.2
  if let .function n _ := decl then
    unless ns.contains n do
      unless ← canDeclareGlobalFunction (← globalRecord env) n do
        return .done (some (← .raise .typeError),fs,ns)
      return .yield (none,i::fs,n::ns)
  return .yield (none,fs,ns)

def pack (fs : List Site) : State := (none,indices fs,names fs)

def fresh (x : Row) (fs : List Site) : List Site :=
  match x with
  | (.binding _,_) => []
  | (.function n make,i) => if n ∈ names fs then [] else [⟨n,make,i⟩]

theorem step (env : EnvId) (x : Row) (fs : List Site) :
    functionStep env x (pack fs) =
      (visit (checkFunction env) (fresh x fs)).bind fun _ =>
        .done (.yield (pack (insert x fs))) := by
  rcases x with ⟨(_|⟨n,make⟩),i⟩
  · rfl
  by_cases h : n ∈ names fs
  · simp only [functionStep,pack,List.contains_iff_mem,h,ite_true,fresh,insert,visit,done_bind]
    rfl
  · simp only [functionStep,pack,List.contains_iff_mem,h,ite_false,fresh,insert,visit,
      checkFunction,Bind.bind,pure,Program.bind_assoc,done_bind,raise_bind]
    congr 1; funext g; congr 1; funext ok; cases ok <;> rfl

def tests : List Row → List Site → List Site
  | [],_ => []
  | x :: xs,fs => fresh x fs ++ tests xs (insert x fs)

def scan (xs : List Row) (fs : List Site) := xs.foldl (fun a x => insert x a) fs

theorem order (xs : List Row) (fs : List Site) :
    (scan xs fs).reverse = fs.reverse ++ tests xs fs := by
  induction xs generalizing fs with
  | nil => simp [scan,tests]
  | cons x xs ih =>
    change (scan xs (insert x fs)).reverse = _
    rw [ih,tests,← List.append_assoc]
    rcases x with ⟨(_|⟨n,make⟩),i⟩
    · simp [insert,fresh]
    · by_cases h : n ∈ names fs <;> simp [insert,fresh,h]

theorem scan_run (env : EnvId) (xs : List Row) (fs : List Site) :
    forIn xs (pack fs) (functionStep env) =
      (visit (checkFunction env) (tests xs fs)).bind fun _ => .done (pack (scan xs fs)) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,step,Bind.bind,Program.bind_assoc,done_bind,
      tests,visit_append,ih]
    rfl

theorem functions (env : EnvId) (ds : List VarScoped) :
    forIn ds.zipIdx.reverse (pack []) (functionStep env) =
      (visit (checkFunction env) (winners ds).reverse).bind fun _ => .done (pack (winners ds)) := by
  have result : scan ds.zipIdx.reverse [] = winners ds := by
    simp only [scan,List.foldl_reverse]; rfl
  have sequence := order ds.zipIdx.reverse []
  rw [result,List.reverse_nil,List.nil_append] at sequence
  rw [scan_run,result,sequence]

def allocate (env : EnvId) (f : Site) : Program Unit := do
  let fn ← f.create env none
  createGlobalFunctionBinding (← globalRecord env) f.name (.object fn) false

def installStep (env : EnvId) (ds : List VarScoped) (i : Nat) (_ : PUnit) :
    Program (ForInStep PUnit) := do
  if let some (.function n make) := ds[i]? then
    let fn ← make env none
    createGlobalFunctionBinding (← globalRecord env) n (.object fn) false
  return .yield .unit

theorem allocation (env : EnvId) (ds : List VarScoped) (fs : List Site)
    (covered : ∀ f ∈ fs, f ∈ winners ds) :
    forIn (indices fs) PUnit.unit (installStep env ds) =
      (visit (allocate env) fs).bind fun _ => .done .unit := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have atSite := lookup (covered f (by simp))
    have tail := ih (fun g hg => covered g (List.mem_cons_of_mem _ hg))
    change forIn (f.index :: indices fs) _ _ = _
    simp only [List.forIn_cons,installStep,atSite,Bind.bind,pure,Program.bind_assoc,done_bind,
      visit,allocate]
    exact congrArg (Program.bind (f.create env none)) (funext fun _ => by
      congr 1; funext g; congr 1; funext u; exact tail)

end Ecma262.Runtime.GlobalAudit
