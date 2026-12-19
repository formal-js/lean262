module

public import Ecma262.Runtime.LoopAudit.Scope
public import Ecma262.Runtime.LoopAudit.Assembly

@[expose] public section

namespace Ecma262.Runtime.LoopAudit
open Grammar ScriptSyntax ReferenceRecords
open ArgumentAudit (followed_assoc)

variable {δ : Dispatch} {r : Realm} {cfg : Config} {opts : Options}
    {inner : Labelled} {l : IR.Labelled} {vars : List IR.VarDecl} {h final : Heap}
    {out : Outcome Completion}

/-- A list ordered from the outermost label to the innermost one. -/
def nested : List JSString → Labelled → Labelled
  | [], loop => breakable loop
  | name :: names, loop => labelled name (nested names loop)

def normalize (names : List JSString) : Completion → Completion
  | .breakLoop v none => .normal (some (v.getD .undefined))
  | .breakLoop v (some target) =>
    if target ∈ names then .normal v else .breakLoop v (some target)
  | c => c

def takeLabel (name : JSString) : Completion → Completion
  | .breakLoop v (some target) =>
    if target = name then .normal v else .breakLoop v (some target)
  | c => c

theorem normalize_cons (name : JSString) (names : List JSString) (c : Completion) :
    takeLabel name (normalize names c) = normalize (name :: names) c := by
  rcases c with _|_|_|⟨_,_|target⟩|_ <;> try rfl
  by_cases mem : target ∈ names <;> simp [normalize,takeLabel,mem]

theorem run_label (name : JSString) (labels : List JSString) :
    run δ (labelled name inner labels) =
      followed (run δ (inner (labels ++ [name]))) (fun c => success (takeLabel name c)) := by
  simp only [labelled,Bind.bind,run_bind]
  congr 1
  funext c
  rcases c with _|_|_|⟨_,_|_⟩|_ <;> first | exact run_done _ | skip
  simp only [takeLabel]
  split <;> exact run_done _

/-- All nested labels are delivered to LoopContinues. Only labelled
breaks targeting this chain are consumed on the outward path. An
unlabelled break belongs to the enclosing BreakableStatement. -/
theorem run_nested (names prior : List JSString) :
    run δ (nested names inner prior) =
      followed (run δ (inner (prior ++ names))) (fun c => success (normalize names c)) := by
  induction names generalizing prior with
  | nil =>
    simp only [nested,breakable,Bind.bind,pure,run_bind,run_done,List.append_nil]
    congr 1
    funext c
    rcases c with _|_|_|⟨_,_|_⟩|_ <;> simp [normalize,unlabelledBreak]
  | cons n ns ih =>
    rw [nested,run_label,ih]
    simp only [followed_assoc,followed_success,List.append_assoc,List.singleton_append,normalize_cons]

theorem labelled_compilation (name : JSString) (s : ScriptBody) :
    ScriptSyntax.production r cfg opts .LabelledStatement
      [.name name,.word [58],.body s] = .ok (.body (s.withLabel name)) := rfl

/-- The labels of a labelled loop, from the outermost to the innermost. -/
def labelChain : List JSString → IR.Labelled → IR.Labelled
  | [], loop => loop
  | name :: names, loop => .label name (labelChain names loop)

theorem wrap (names : List JSString) :
    names.foldr (fun name s => s.withLabel name) (loopBody l vars) =
      {code := .labelled (labelChain names l),labelledRun := some (labelChain names l),variables := vars} := by
  induction names with
  | nil => rfl
  | cons n ns ih => rw [List.foldr_cons,ih]; rfl

/-- The labelled denotation of a loop whose own denotation is `breakable inner`. -/
theorem labels_denote (loop : l.denote r = breakable inner) (names : List JSString) :
    (labelChain names l).denote r = nested names inner := by
  induction names with
  | nil => exact loop
  | cons n ns ih => simp only [labelChain,IR.Labelled.denote,ih,nested]

theorem labelled_execution (loop : l.denote r = breakable inner) (names : List JSString) :
    let compiled := names.foldr (fun name s => s.withLabel name) (loopBody l vars)
    Runs δ h (compiled.run r) final out ↔ ∃ answer, Runs δ h (inner names) final answer ∧
      out = answer.map (normalize names) := by
  dsimp only
  rw [wrap]
  change run δ ((labelChain names l).denote r []) _ _ _ ↔ _
  rw [labels_denote loop]
  rw [run_nested,List.nil_append]
  constructor
  · rintro (⟨_,_,ran,rfl,rfl⟩|⟨_,err,rfl⟩)
    · exact ⟨_,ran,rfl⟩
    · exact ⟨_,err,rfl⟩
  · rintro ⟨(_|_),step,rfl⟩
    · exact .inr ⟨_,step,rfl⟩
    · exact .inl ⟨_,_,step,rfl,rfl⟩

end Ecma262.Runtime.LoopAudit
