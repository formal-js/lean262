module

public import Ecma262.Runtime.EnvironmentRecords.Interface
public import Ecma262.Runtime.DynamicAudit.Eval

@[expose] public section

namespace Ecma262.Runtime.EvalEarlyAudit
open EnvironmentRecords
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Follow lexical environments to the first one which binds this. An
arrow's own function slots cannot supply the flags. A module stops the
search even though its this value is undefined. -/
inductive Location (h : Heap) : Bool → EvalLocation → Prop
  | indirect : Location h false {}
  | global (whereThis : CurrentThis h j (.global g)) : Location h true {}
  | module (whereThis : CurrentThis h j (.module m)) : Location h true {}
  | function (whereThis : CurrentThis h j (.function f))
      (found : h.objects f.functionObject = some c)
      (code : c.flavor = .function slots) :
      Location h true ⟨true,hasSuper (homeOf h) (.function f),
        c.constructorKind == .derived,slots.fieldInitializerName.isSome⟩

variable {δ : Dispatch} {h final : Heap} {l : EvalLocation} {direct : Bool}
  {i j : EnvId} {f : FunctionEnv} {c : Cell} {slots : FunctionSlots}

/-- The home-object test which evalLocation performs on the selected
record is precisely the result of calling HasSuperBinding on that record. -/
theorem binding (whereThis : CurrentThis h j (.function f))
    (found : h.objects f.functionObject = some c) :
    hasSuper (homeOf h) (.function f) = c.homeObject.isSome ∧
    ∀ r : Realm, Runs δ h (perform r j .hasSuperBinding) h (.ok c.homeObject.isSome) := by
  obtain ⟨_,_,_,_,path⟩ := whereThis
  obtain ⟨atEnv,this⟩ := path.target
  change f.hasThis = true at this
  have eq : hasSuper (homeOf h) (.function f) = c.homeObject.isSome := by
    simp [hasSuper,FunctionEnv.hasSuper,this,homeOf,found]
  exact ⟨eq,fun _ => (super_binding_iff atEnv (fun _ => ⟨_,found⟩)).mpr ⟨rfl,congrArg _ eq.symm⟩⟩

/-- Exact finite-run characterization, also ruling out abrupt completions
and observable mutations while the receiver environment is being found.
No well-formedness or termination assumption about arbitrary heaps. -/
theorem location {out : Outcome EvalLocation} :
    Runs δ h (evalLocation direct) final out ↔
      ∃ loc, final = h ∧ out = .ok loc ∧ Location h direct loc := by
  constructor
  · intro run
    cases direct with
    | false => cases run; exact ⟨_,rfl,rfl,.indirect⟩
    | true =>
      simp only [evalLocation,ite_true,bind,this_bind_iff] at run
      obtain ⟨j,e,current,rest⟩ := run
      obtain ⟨_,_,_,_,path⟩ := show CurrentThis _ _ _ from current
      have which := (this_iff_kind _).mp path.target.2
      rcases which with ⟨g,rfl⟩|⟨m,rfl⟩|⟨f,rfl,_⟩
      · cases rest; exact ⟨_,rfl,rfl,.global current⟩
      · cases rest; exact ⟨_,rfl,rfl,.module current⟩
      · cases rest with
        | step cmd next =>
          obtain ⟨c,found,rfl,rfl⟩ := evidence cmd
          have info := (binding (δ := δ) current found).1
          simp only [Program.bind] at next
          have slot : ∃ slots, c.flavor = .function slots := by
            cases kind : c.flavor <;> first | exact ⟨_,rfl⟩ | skip
            all_goals simp only [kind] at next; exact False.elim (no_required next)
          obtain ⟨slots,kind⟩ := slot
          simp only [kind] at next
          cases next
          have loc := Location.function current found kind
          rw [info] at loc
          exact ⟨_,rfl,rfl,loc⟩
  · rintro ⟨_,rfl,rfl,loc⟩
    cases loc with
    | indirect => exact .done
    | global current | module current =>
      simp only [evalLocation,ite_true,bind,this_bind_iff]
      exact ⟨_,_,current,.done⟩
    | function current found kind =>
      simp only [evalLocation,ite_true,bind,this_bind_iff]
      rw [(binding (δ := δ) current found).1]
      refine ⟨_,_,current,.step (.read found) ?_⟩
      simp only [Program.bind,kind]
      exact .done

theorem current_unique {e e' : Environment}
    (left : CurrentThis h i e) (right : CurrentThis h j e') : i = j ∧ e = e' := by
  obtain ⟨a,k,top,env,path⟩ := left
  obtain ⟨b,m,top',env',path'⟩ := right
  have := Option.some.inj (top.symm.trans top')
  subst b
  have := Option.some.inj (env.symm.trans env')
  subst m
  exact path.unique path'

theorem unique {l' : EvalLocation} (p : Location h direct l) (q : Location h direct l') :
    l = l' := by
  cases p <;> cases q <;> try rfl
  all_goals grind [current_unique]

/-- A direct eval in an arrow, through any number of intermediate lexical
records in its outer chain. The outer non-lexical function
may still have an uninitialized this binding, e.g. before super(). -/
theorem arrow {top : ExecutionContext} {a : FunctionEnv} {k : EnvId}
    (head : h.contexts.head? = some top) (lex : top.lexical = some i)
    (first : h.envs i = some (.function a)) (lexical : a.thisBinding = .lexical)
    (outer : a.outer = some k) (rest : Receiver h k j (.function f))
    (found : h.objects f.functionObject = some c) (code : c.flavor = .function slots) :
    Runs δ h (evalLocation true) h
      (.ok ⟨true,c.homeObject.isSome,c.constructorKind == .derived,
            slots.fieldInitializerName.isSome⟩) := by
  have current : CurrentThis h j (.function f) :=
    ⟨top,i,head,lex,.skip first (by simp [Environment.hasThis,FunctionEnv.hasThis,lexical]) outer rest⟩
  rw [← (binding (δ := δ) current found).1]
  exact location.mpr ⟨_,rfl,rfl,.function current found code⟩

end Ecma262.Runtime.EvalEarlyAudit
