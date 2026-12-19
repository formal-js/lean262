module

public import Ecma262.Runtime.FunctionInvoke.Public

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionInvoke
open ReferenceRecords
open RegExpReplaceAudit (decimalKey run_decimal readKey readLength run_length length_bound)
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {fn o obj proto target : ObjectId} {args xs : List Value}
  {v x y recv value array ctor : Value} {n i : Nat}
  {c : Cell} {e reason : Abrupt}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FunctionPrototype (Link Installed Op publicCall observed installed)
open WeakConstructors (enter)
open CollectionAbrupt (Published)

open ComparisonAudit

/-- A bound function goes through the full operator at the next hop.
The loop relation already proved in ComparisonAudit accounts for every
finite chain of such hops. Expose one step without a fuel parameter. -/
def resume (δ : Dispatch) (r : Realm) (v : Value) : Decision → Effect Bool
  | .inl (.object target,true) => Instance δ r v (.object target,true)
  | .inl _ => unavailable
  | .inr b => success b

theorem unfold_instance (s : State) :
    Instance δ r v s = followed (inspect δ r v s) (resume δ r v) := by
  funext h f out
  apply propext
  constructor
  · intro it
    cases it with
    | abrupt step => exact .inr ⟨_,step,rfl⟩
    | result step => exact .inl ⟨_,_,step,rfl,rfl⟩
    | bound step next => exact .inl ⟨_,_,step,next⟩
  · rintro (⟨_,⟨(_|_|_|_|_|_|_|o),custom⟩|b,step,next⟩|⟨_,step,rfl⟩)
    all_goals first | exact .abrupt step | skip
    all_goals first | (obtain ⟨rfl,rfl⟩ := next; exact .result step) | skip
    all_goals cases custom <;> first | exact .bound step next | exact False.elim next

def searchPath (δ : Dispatch) (fn : ObjectId) : Value → Effect Bool
  | .object obj => followed (readKey δ fn (key "prototype")) fun proto =>
      followed (expectObject proto) fun target => Chain δ target obj
  | _ => success false

def byCell (δ : Dispatch) (r : Realm) (fn : ObjectId) (v : Value) (cell : Cell) : Effect Bool :=
  match cell.flavor with
  | .bound target _ _ => Instance δ r v (.object target,true)
  | _ => searchPath δ fn v

/-- Non-callable objects in the inherited method yield false. The
same objects in the fallback of InstanceofOperator throw TypeError. -/
def withoutHook (δ : Dispatch) (r : Realm) (fn : ObjectId) (v : Value) (op : Bool) :=
  followed (objectSlot fn) fun cell =>
    if cell.callable then byCell δ r fn v cell
    else if op then ReferenceRecords.failure .typeError else success false

private theorem search_path :
    followed (search δ fn v) (resume δ r v) = searchPath δ fn v := by
  cases v <;> try exact followed_success _ _
  simp only [search,searchPath,readKey,followed_assoc,followed_success]
  exact congrArg (followed _) (funext fun proto =>
    congrArg (followed _) (funext fun target => ArgumentAudit.followed_done _))

private theorem resume_cell :
    followed (ordinary δ fn v c) (resume δ r v) = byCell δ r fn v c := by
  unfold ordinary byCell
  cases c.flavor <;> first | exact search_path | exact followed_success _ _

theorem resume_fallback (op : Bool) :
    followed (fallback δ (.object fn) v op) (resume δ r v) = withoutHook δ r fn v op := by
  simp only [fallback,withoutHook,slot,followed_assoc,followed_success,expectObject]
  funext h f out
  apply propext
  cases live : h.objects fn with
  | none => simp [followed,objectSlot,live]
  | some c =>
    rw [object_at live,object_at live]
    cases c.callable
    · cases op <;> simp only [Bool.false_eq_true,ite_false,ite_true,followed_failure,
        followed_success,resume]
    · simp only [ite_true,followed_assoc,object_at live,resume_cell]

theorem inherited :
    run δ (ordinaryHasInstance r (.object fn) v) = withoutHook δ r fn v false := by
  rw [run_ordinary,unfold_instance,inspect,resume_fallback]

def lookup (δ : Dispatch) (r : Realm) (target : ObjectId) :=
  followed (readKey δ target (.sym r.hasInstanceSymbol)) handler

def custom (δ : Dispatch) (r : Realm) (target : ObjectId) (v : Value) :=
  followed (lookup δ r target) fun
    | none => withoutHook δ r target v true
    | some method => followed (dispatchCall δ (.object method) (.object target) [v]) fun a =>
        success (a.toBoolean r.options.web)

theorem operator :
    Instance δ r v (.object target,true) = custom δ r target v := by
  rw [unfold_instance,inspect,consult,followed_assoc,custom]
  apply congrArg (followed _)
  funext maybe
  cases maybe
  · exact resume_fallback true
  · simp only [followed_assoc,followed_success,resume]

theorem bound (found : h.objects fn = some c) (live : c.callable = true)
    (flavor : c.flavor = .bound target recv xs) :
    Runs δ h (ordinaryHasInstance r (.object fn) v) final out ↔
      custom δ r target v h final out := by
  rw [bound_iff found live flavor,← operator,← run_instanceof]
  rfl

variable {b : Bool}

theorem custom_ok :
    custom δ r target v h final (.ok b) ↔
      (∃ m, lookup δ r target h m (.ok none) ∧ withoutHook δ r target v true m final (.ok b)) ∨
      ∃ m hook answer, lookup δ r target h m (.ok (some hook)) ∧
        dispatchCall δ (.object hook) (.object target) [v] m final (.ok answer) ∧
        b = answer.toBoolean r.options.web := by
  rw [custom,followed_ok]
  constructor
  · rintro ⟨m,_|hook,got,step⟩
    · exact .inl ⟨m,got,step⟩
    obtain ⟨_,answer,ran,rfl,eq⟩ := followed_ok.mp step
    exact .inr ⟨m,hook,answer,got,ran,Except.ok.inj eq⟩
  · rintro (⟨m,got,step⟩|⟨m,hook,answer,got,ran,rfl⟩)
    · exact ⟨m,none,got,step⟩
    · exact ⟨m,some hook,got,followed_ok.mpr ⟨_,_,ran,rfl,rfl⟩⟩

theorem custom_error :
    custom δ r target v h final (.error e) ↔
      lookup δ r target h final (.error e) ∨
      (∃ m, lookup δ r target h m (.ok none) ∧ withoutHook δ r target v true m final (.error e)) ∨
      ∃ m hook, lookup δ r target h m (.ok (some hook)) ∧
        dispatchCall δ (.object hook) (.object target) [v] m final (.error e) := by
  rw [custom,followed_error]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨m,_|hook,got,step⟩
    · exact .inl ⟨m,got,step⟩
    · refine .inr ⟨m,hook,got,?_⟩
      rcases followed_error.mp step with bad|⟨_,_,_,_,eq⟩
      · exact bad
      · contradiction
  · rintro (⟨m,got,step⟩|⟨m,hook,got,bad⟩)
    · exact ⟨m,none,got,step⟩
    · exact ⟨m,some hook,got,followed_error.mpr (.inl bad)⟩

theorem path_ok :
    searchPath δ fn (.object obj) h final (.ok b) ↔
      ∃ m proto, readKey δ fn (key "prototype") h m (.ok (.object proto)) ∧
        Chain δ proto obj m final (.ok b) := by
  rw [searchPath,followed_ok]
  constructor
  · rintro ⟨m,p,got,step⟩
    cases p <;> simp only [expectObject,followed_failure,ReferenceRecords.failure,
      reduceCtorEq,and_false,followed_success] at step
    exact ⟨_,_,got,step⟩
  · rintro ⟨_,proto,got,walk⟩
    exact ⟨_,.object proto,got,by rw [expectObject,followed_success]; exact walk⟩

theorem path_error :
    searchPath δ fn (.object obj) h final (.error e) ↔
      readKey δ fn (key "prototype") h final (.error e) ∨
      (∃ p, readKey δ fn (key "prototype") h final (.ok p) ∧
        (∀ o, p ≠ .object o) ∧ e = .fault .typeError) ∨
      ∃ m proto, readKey δ fn (key "prototype") h m (.ok (.object proto)) ∧
        Chain δ proto obj m final (.error e) := by
  rw [searchPath,followed_error]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨m,p,got,step⟩
    cases p <;> simp only [expectObject,followed_failure,ReferenceRecords.failure,
      Except.error.injEq,followed_success] at step
    all_goals first
      | exact .inr ⟨_,_,got,step⟩
      | (obtain ⟨rfl,rfl⟩ := step; exact .inl ⟨_,got,fun _ => by intro eq; contradiction,rfl⟩)
  · rintro (⟨p,got,primitive,rfl⟩|⟨_,proto,got,walk⟩)
    · refine ⟨_,_,got,?_⟩
      have eq : expectObject p = ReferenceRecords.failure .typeError := by
        cases p <;> first | rfl | exact False.elim (primitive _ rfl)
      rw [eq,followed_failure]; exact ⟨rfl,rfl⟩
    · exact ⟨_,.object proto,got,by rw [expectObject,followed_success]; exact walk⟩

end Ecma262.Runtime.FunctionInvoke
