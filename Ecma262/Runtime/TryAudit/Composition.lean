module

public import Ecma262.Runtime.TryAudit.Static

@[expose] public section

namespace Ecma262.Runtime.TryAudit
open Grammar ScriptSyntax ReferenceRecords
open LoopAudit (pieces compile accepted Slot slot reify restoreHeap)
open ArgumentAudit (inspect)

def distinct : Option CatchParameter → Prop
  | none => True
  | some p => p.boundNames.Nodup

def catches (δ : Dispatch) (p : Option CatchParameter) (s : Statement) (v : Value) :
    Effect Completion :=
  match p with
  | none => run δ s
  | some b => fun h final answer =>
    ∃ ctx stack i after, h.contexts = ctx :: stack ∧ h.envs i = none ∧
      inside δ b s v i (enter h ctx stack i b.boundNames) after answer ∧
      final = restoreHeap ctx after

section
variable {δ : Dispatch} {r : Realm} {opts : Options} {cfg source : Config}
    {path : List Nat} {tail : Bool} {ts : Grammar.Stream} {args : List Argument}
    {ps : List Piece} {s : ScriptBody} {a : Arms} {p : Option CatchParameter}

theorem run_catch (valid : distinct p) (v : Value) (body : Statement) :
    run δ (catchClause p body v) = catches δ p body v := by
  cases p with
  | none => rfl
  | some b =>
    funext h final answer
    apply propext
    change Runs δ h _ _ _ ↔ _
    cases stack : h.contexts with
    | nil =>
      simp only [catchClause,Bind.bind,EnvironmentRecords.context_iff,catches,stack,
        List.head?_nil,reduceCtorEq,false_and,exists_false]
    | cons ctx below =>
      rw [catch_iff valid stack]
      constructor
      · rintro ⟨i,after,proof⟩
        exact ⟨ctx,below,i,after,stack,proof⟩
      · rintro ⟨ctx',below',i,after,top,proof⟩
        rw [stack,List.cons.injEq] at top
        obtain ⟨rfl,rfl⟩ := top
        exact ⟨i,after,proof⟩

/-- The BoundNames of a lowered CatchParameter are distinct. -/
def paramDistinct : Option IR.CatchParam → Prop
  | none => True
  | some c => c.names.Nodup

theorem distinct_denote (r : Realm) (p : Option IR.CatchParam) :
    distinct (p.map (IR.CatchParam.denote r)) ↔ paramDistinct p := by
  rcases p with _|_|_ <;> rfl

def Arms.valid : Arms → Prop
  | .caught _ p | .both _ p _ => paramDistinct p
  | .cleanup _ => True

def Arms.respond (a : Arms) (δ : Dispatch) (r : Realm) (c : Completion) : Effect Completion :=
  match c,a.handler with
  | .throw v,some (s,p) => inspect (catches δ (p.map (IR.CatchParam.denote r)) (s.run r) v) (reify r)
  | _,_ => success c

theorem respond_eq (valid : a.valid) (c : Completion) :
    handle δ r (a.catcher r) c = a.respond δ r c := by
  cases c <;> cases a <;> first | rfl | skip
  all_goals
    change inspect (run δ (catchClause _ _ _)) _ = _
    rw [run_catch ((distinct_denote r _).mpr valid)]
    rfl

/-- The effect used at the parse boundary. The only child runs
are translated blocks and the binding initializer. -/
def Arms.effect (a : Arms) (δ : Dispatch) (r : Realm) (s : ScriptBody) : Effect Completion :=
  followed (record δ r (s.run r)) fun block =>
    followed (a.respond δ r block) (close δ r (a.finish r))

theorem run_program (valid : a.valid) :
    run δ ((a.program s).run r) = a.effect δ r s := by
  rw [Arms.program_run]
  simp only [run_try,execution,respond_eq valid,Arms.effect]

end
/-- Each immediate child has been translated at its indexed path and
tail position by the compiler's own traversal. Only the shape of its
result is assumed. The distinctness invariant is discharged at Catch. -/
inductive Typed : List Slot → List Piece → Prop
  | nil : Typed [] []
  | word (rest : Typed slots ps) : Typed (.word text :: slots) (.word text :: ps)
  | block (rest : Typed slots ps) : Typed (.call .Block :: slots) (.block s locals :: ps)
  | expr (rest : Typed slots ps) : Typed (.call .Expression :: slots) (.expr e :: ps)
  | name (rest : Typed slots ps) : Typed (.call .BindingIdentifier :: slots) (.name n :: ps)
  | pattern (rest : Typed slots ps) :
      Typed (.call .BindingPattern :: slots) (.pattern (.binding p) :: ps)
  | param (p : Parameter) (rest : Typed slots ps) :
      Typed (.call .CatchParameter :: slots) (p.piece :: ps)
  | handler (valid : paramDistinct p) (rest : Typed slots ps) :
      Typed (.call .Catch :: slots) (.handler s p :: ps)
  | cleanup (rest : Typed slots ps) : Typed (.call .Finally :: slots) (.cleanup f :: ps)

variable {r : Realm} {opts : Options} {cfg source : Config} {path : List Nat} {tail : Bool}
    {ts : Grammar.Stream} {args : List Argument} {ps : List Piece}

theorem typed_arms {form : Form} (typed : Typed form.slots ps) :
    ∃ a : Arms, ∃ s locals, a.form = form ∧ a.valid ∧ ps = a.parts s locals := by
  cases form <;> cases typed <;> rename_i next <;> cases next <;> rename_i more <;> cases more
  · rename_i ok done
    cases done
    exact ⟨.caught _ _,_,_,rfl,ok,rfl⟩
  · rename_i done
    cases done
    exact ⟨.cleanup _,_,_,rfl,trivial,rfl⟩
  · rename_i ok next
    cases next; rename_i done; cases done
    exact ⟨.both _ _ _,_,_,rfl,ok,rfl⟩

theorem typed_catch {flag : Bool} (typed : Typed (catchSlots flag) ps) :
    ∃ p : Option Parameter, ∃ s locals, p.isSome = flag ∧ ps = CatchParts p s locals := by
  cases flag <;> cases typed <;> rename_i next <;> cases next
  · rename_i done; cases done
    exact ⟨none,_,_,rfl,rfl⟩
  · rename_i param
    cases param with
    | param p more =>
      cases more; rename_i block; cases block; rename_i done; cases done
      exact ⟨some p,_,_,rfl,rfl⟩

theorem parsed_parameter (d : Parse source .CatchParameter args ts)
    (parts : pieces r opts .CatchParameter (root d).children path cfg tail = .ok ps)
    (typed : Typed ((root d).children.map slot) ps) :
    ∃ p : Parameter, ps = [p.piece] ∧ compile r opts (root d) path cfg tail = .ok p.piece := by
  rcases parameter_shape d with shape|shape <;> rw [shape] at typed <;> cases typed
  · rename_i n done; cases done
    cases d; rename_i done; cases done
    exact ⟨.name n,rfl,compile_parameter (p := .name n) parts⟩
  · rename_i p done; cases done
    cases d; rename_i done; cases done
    exact ⟨.pattern p,rfl,compile_parameter (p := .pattern p) parts⟩

theorem parsed_finally (d : Parse source .Finally args ts)
    (parts : pieces r opts .Finally (root d).children path cfg tail = .ok ps)
    (typed : Typed ((root d).children.map slot) ps) :
    ∃ s locals, ps = [.word [102,105,110,97,108,108,121],.block s locals] ∧
      compile r opts (root d) path cfg tail = .ok (.cleanup s) := by
  rw [finally_shape] at typed
  cases typed; rename_i block; cases block; rename_i done; cases done
  cases d; rename_i done; cases done
  exact ⟨_,_,rfl,compile_finally parts⟩

end Ecma262.Runtime.TryAudit
