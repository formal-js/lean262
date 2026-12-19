module

public import Ecma262.Runtime.MathAudit.Dispatch
public import Ecma262.Runtime.BufferConstructors.Creation
public import Ecma262.Runtime.CollectionAbruptBase
public import Ecma262.ValueDomain.Trig.Combined
public import Ecma262.SumProof

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.MathAudit
open ReferenceRecords ValueDomain
open WeakConstructors (enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {op : MathMethod} {fn : ObjectId}
  {args : List Value} {recv : Value} {out : Outcome Value} {δ : Dispatch}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The public wrapper restores the caller and turns a native fault into
a language exception allocated in the method's creation realm. -/
def Public (r : Realm) (fn : ObjectId) (p : Effect Value) : Effect Value := fun h final out =>
  ∃ last, final = {last with contexts := h.contexts} ∧
    match out with
    | .ok v => p (enter h r fn) last (.ok v)
    | .error e => ∃ mid raw, p (enter h r fn) mid (.error raw) ∧
        CollectionAbrupt.Published r mid raw last e

theorem Linked.operation (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    Public r fn (run dispatch (mathMethod r op args)) h final out := by
  rw [link.call_iff,wrap,GlobalAudit.restored]
  cases out <;> simp only [Public,enter,run,BufferConstructors.exposed_ok,
    CollectionAbrupt.expose_error,and_comm]

/-- No assumptions on the argument values. In particular, object conversion
can make arbitrary calls, mutate the heap, or throw part way through. -/
def num (δ : Dispatch) (cfg : RealmOptions) (v : Value) : Effect Number :=
  run δ (interpret (toNumber cfg v))

def coerce (δ : Dispatch) (cfg : RealmOptions) : List Value → Effect (List Number)
  | [] => success []
  | v::vs => followed (num δ cfg v) fun n =>
      followed (coerce δ cfg vs) fun ns => success (n::ns)

private theorem loop (f : α → Eval β) (xs : List α) (acc : List β) :
    List.mapM.loop f xs acc = Eval.bind (xs.mapM f) (fun rest => .done (acc.reverse ++ rest)) := by
  induction xs generalizing acc with
  | nil =>
    change Eval.done acc.reverse = .done (acc.reverse ++ [])
    rw [List.append_nil]
  | cons x xs ih =>
    simp only [List.mapM,List.mapM.loop,Bind.bind,Ecma262.Eval.bind_bind]
    apply congrArg (Eval.bind (f x))
    funext y
    rw [ih (y :: acc),ih [y],Ecma262.Eval.bind_bind]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
      List.singleton_append,Eval.bind]

private theorem mapM_cons (f : α → Eval β) (x : α) (xs : List α) :
    (x::xs).mapM f = Eval.bind (f x) (fun y => Eval.bind (xs.mapM f) (fun ys => .done (y::ys))) := by
  change Eval.bind (f x) (fun y => List.mapM.loop f xs [y]) = _
  simp only [loop f xs [_],List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

theorem coerce_all (δ : Dispatch) (cfg : RealmOptions) (vs : List Value) :
    run δ (interpret (vs.mapM (toNumber cfg))) = coerce δ cfg vs := by
  induction vs with
  | nil => exact run_done []
  | cons x xs ih =>
    simp only [mapM_cons,interpret_bind,run_bind,ih,coerce,num]
    congr 1; funext n; congr 1; funext ns
    exact run_done _

theorem coerce_numbers (cfg : RealmOptions) (ns : List Number) :
    (ns.map Value.number).mapM (toNumber cfg) = .done ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.map_cons,mapM_cons,ih]; rfl

/-- Both constraints from the implementation-approximated clauses. The
mathematical ideal is determined, and the result satisfies the mandatory
interval when one is prescribed. No numerical tolerance is stipulated. -/
def Choice (r : Realm) (a : MathInput) (n : Number) : Prop :=
  a.decision = .exact n ∨
  ∃ (req : Math.Request) (delegated : a.decision = .external req) (z : Real),
    Approximation.Target req z ∧ (∀ w, Approximation.Target req w → w = z) ∧
    n = r.mathPolicy.approximate a req delegated ∧ Angles.Within a n

theorem choice_iff {a : MathInput} {n : Number} : Choice r a n ↔ n = r.mathPolicy.resolve a := by
  constructor
  · rintro (fixed|⟨req,d,_,_,_,eq,_⟩)
    · exact (r.mathPolicy.resolve_exact a fixed).symm
    · exact eq.trans (r.mathPolicy.resolve_external a d).symm
  · rintro rfl
    exact Approximation.resolve r.mathPolicy a

def PowerChoice (r : Realm) (x y n : Number) : Prop :=
  x.exponentiate y = .exact n ∨ (x.exponentiate y = .approximate x y ∧
  (∃ z, Approximation.Target (.power x y) z ∧
    ∀ w, Approximation.Target (.power x y) w → w = z) ∧ n = r.power x y)

def raised (r : Realm) (x y : Number) : Number :=
  match x.exponentiate y with
  | .exact n => n
  | .approximate a b => r.power a b

theorem power_iff {x y n : Number} : PowerChoice r x y n ↔ n = raised r x y := by
  constructor
  · rintro (fixed|⟨req,_,rfl⟩) <;> simp [raised, *]
  · rintro rfl
    unfold raised
    cases eq : x.exponentiate y with
    | exact => exact .inl eq
    | approximate a b =>
      obtain ⟨rfl,rfl,z,t⟩ := Approximation.power eq
      exact .inr ⟨eq,⟨z,t,fun _ h => h.unique t⟩,rfl⟩

def lift (δ : Dispatch) (cfg : RealmOptions) (v : Value) (f : Number → Number) :
    Effect Value := followed (num δ cfg v) fun n => success (.number (f n))

/-- The method consumes exactly the arguments required by the clause.
Every variadic conversion finishes before even a NaN or infinity check.
sumPrecise instead uses its own iterator and abrupt-close semantics. -/
def action (δ : Dispatch) (r : Realm) (args : List Value) : MathMethod → Effect Value
  | .abs => lift δ r.options (argument args 0) Math.absValue
  | .ceil => lift δ r.options (argument args 0) (Math.integerValue .ceil)
  | .floor => lift δ r.options (argument args 0) (Math.integerValue .floor)
  | .round => lift δ r.options (argument args 0) (Math.integerValue .round)
  | .trunc => lift δ r.options (argument args 0) (Math.integerValue .trunc)
  | .clz32 => lift δ r.options (argument args 0) Math.clz32Value
  | .fround => lift δ r.options (argument args 0) Buffer.Format.binary32.narrow
  | .f16round => lift δ r.options (argument args 0) Buffer.Format.binary16.narrow
  | .sign => lift δ r.options (argument args 0) Math.signValue
  | .sqrt => lift δ r.options (argument args 0) Math.sqrtValue
  | .sumPrecise => SumProof.Evaluation δ r (argument args 0)
  | .imul => followed (num δ r.options (argument args 0)) fun x =>
    followed (num δ r.options (argument args 1)) fun y =>
      success (.number (.ofInt (x.bits * y.bits).toInt))
  | .unary op => followed (num δ r.options (argument args 0)) fun x =>
    success (.number (r.mathPolicy.resolve (.unary op x)))
  | .atan2 => followed (num δ r.options (argument args 0)) fun y =>
    followed (num δ r.options (argument args 1)) fun x =>
    success (.number (r.mathPolicy.resolve (.atan2 y x)))
  | .pow => followed (num δ r.options (argument args 0)) fun x =>
    followed (num δ r.options (argument args 1)) fun y => success (.number (raised r x y))
  | .hypot => followed (coerce δ r.options args) fun ns =>
    success (.number (r.mathPolicy.resolve (.hypot ns)))
  | .max => followed (coerce δ r.options args) fun ns =>
    success (.number (ns.foldl Math.greater (.inf true)))
  | .min => followed (coerce δ r.options args) fun ns =>
    success (.number (ns.foldl Math.lesser (.inf false)))

private theorem pure_eval (x : α) : run δ (interpret (pure x)) = success x := run_done _

private theorem lift_run (cfg : RealmOptions) (v : Value) (f : Number → Number) :
    run δ (mathNumber (Math.lift1 f cfg v)) = lift δ cfg v f := by
  simp only [mathNumber,Math.lift1,Bind.bind,interpret_bind,Program.bind_assoc,run_bind,lift,num]
  congr 1; funext x; rw [pure_eval,followed_success]; exact run_done _

theorem action_eq (q : MathMethod) :
    run δ (mathMethod r q args) = action δ r args q := by
  cases q with
  | abs | ceil | clz32 | floor | fround | f16round | round | sign | sqrt | trunc =>
    simp only [mathMethod,action]
    exact lift_run _ _ _
  | sumPrecise =>
    funext h g out
    exact propext (SumProof.method_iff args)
  | imul =>
    simp only [mathMethod,mathNumber,Math.imul,Bind.bind,interpret_bind,
      Program.bind_assoc,run_bind,action,num]
    congr 1; funext x; congr 1; funext y; rw [pure_eval,followed_success]; exact run_done _
  | unary =>
    simp only [mathMethod,Bind.bind,run_bind,action,num]
    congr 1; funext x; exact run_done _
  | atan2 =>
    simp only [mathMethod,Bind.bind,run_bind,action,num]
    congr 1; funext y; congr 1; funext x; exact run_done _
  | hypot =>
    simp only [mathMethod,Bind.bind,run_bind,coerce_all,action]
    congr 1; funext ns; exact run_done _
  | pow =>
    simp only [mathMethod,Math.pow,Bind.bind,interpret_bind,Program.bind_assoc,run_bind,action,num]
    congr 1; funext x; congr 1; funext y
    rw [pure_eval,followed_success]
    unfold raised
    cases x.exponentiate y <;> exact run_done _
  | max | min =>
    simp only [mathMethod,mathNumber,Math.max,Math.min,Bind.bind,interpret_bind,
      Program.bind_assoc,run_bind,coerce_all,action]
    congr 1; funext ns; rw [pure_eval,followed_success]; exact run_done _

theorem Linked.public_iff (link : Linked r h op fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    Public r fn (action dispatch r args op) h final out := by
  rw [link.operation,action_eq]

def methodOf : MathInput → MathMethod
  | .unary op _ => .unary op
  | .atan2 .. => .atan2
  | .hypot _ => .hypot

def arguments : MathInput → List Value
  | .unary _ x => [.number x]
  | .atan2 y x => [.number y,.number x]
  | .hypot ns => ns.map Value.number

theorem numeric (r : Realm) (a : MathInput) :
    mathMethod r (methodOf a) (arguments a) = .done (.number (r.mathPolicy.resolve a)) := by
  cases a with
  | unary | atan2 => rfl
  | hypot ns =>
    simp only [methodOf,mathMethod,arguments,coerce_numbers]
    rfl

theorem Linked.numbers (a : MathInput) (link : Linked r h (methodOf a) fn) :
    Runs dispatch h (call (.object fn) recv (arguments a)) final out ↔
    final = h ∧ ∃ n, out = .ok (.number n) ∧ Choice r a n := by
  rw [link.result (numeric r a)]
  simp only [choice_iff,exists_eq_right]

theorem Linked.power (x y : Number) (link : Linked r h .pow fn) :
    Runs dispatch h (call (.object fn) recv [.number x,.number y]) final out ↔
    final = h ∧ ∃ n, out = .ok (.number n) ∧ PowerChoice r x y n := by
  have eq : mathMethod r .pow [.number x,.number y] = .done (.number (raised r x y)) := by
    have ev : interpret (Math.pow r.options (.number x) (.number y)) =
        Program.done (x.exponentiate y) := rfl
    simp only [mathMethod,argument,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,ev,raised]
    cases x.exponentiate y <;> rfl
  rw [link.result eq]
  simp only [power_iff,exists_eq_right]

/-- Over implementations, each delegated input admits exactly the
permitted interval. Its selection can be changed while holding every
other input fixed. The same operation on that input remains stable. -/
theorem possible (p : MathPolicy) (a : MathInput) (n : Number) :
    (∃ q : MathPolicy, q.resolve a = n ∧ ∀ b, b ≠ a → q.resolve b = p.resolve b) ↔
    a.decision = .exact n ∨ (∃ req, a.decision = .external req ∧ a.allowed n) := by
  constructor
  · rintro ⟨q,rfl,_⟩
    cases eq : a.decision with
    | exact x => exact .inl (congrArg _ (q.resolve_exact a eq).symm)
    | external req => exact .inr ⟨_,rfl,q.resolve_allowed a eq⟩
  · rintro (e|⟨req,d,allowed⟩)
    · exact ⟨p,p.resolve_exact _ e,fun _ _ => rfl⟩
    let q : MathPolicy := {
      approximate := fun b k eq => if b = a then n else p.approximate b k eq
      interval := by
        intro b k eq
        split
        · subst b; exact allowed
        · exact p.interval _ _ _ }
    refine ⟨q,?_,?_⟩
    · rw [q.resolve_external a d]
      exact ite_eq_left rfl
    · intro b ne
      cases e : b.decision with
      | exact => rw [q.resolve_exact b e,p.resolve_exact b e]
      | external =>
        rw [q.resolve_external b e,p.resolve_external b e]
        exact ite_eq_right ne

/-- The per-input constraint is both necessary and realizable through a
fresh installation and the actual public call, including cross-realm use. -/
theorem realizable (initial r : Realm) (opts : ScriptSyntax.Options)
    (host : Host) (policy : Option Sort.Policy) (h : Heap) (next : Nat)
    (vacant : h.objects r.mathObject = none) (bound : r.mathObject.id < next)
    (free : RealmStages.Clear ⟨h,next⟩) (a : MathInput) (recv : Value) (n : Number) :
    (∃ p : MathPolicy, let owner := {r with mathPolicy := p}
      (∀ b, b ≠ a → p.resolve b = r.mathPolicy.resolve b) ∧
      ∃ g fn, Runs (RealmStages.stageDispatch owner) h (installMath owner) g (.ok ()) ∧
        Installed owner g ∧ Runs (ecmaDispatch initial opts host policy) g (get owner.mathObject (.str (name (methodOf a))))
          g (.ok (.object fn)) ∧ Linked owner g (methodOf a) fn ∧
        Runs (ecmaDispatch initial opts host policy) g (call (.object fn) recv (arguments a)) g (.ok (.number n))) ↔
    a.decision = .exact n ∨ (∃ req, a.decision = .external req ∧ Angles.Within a n) := by
  rw [← Angles.allowed,← possible r.mathPolicy]
  constructor
  · rintro ⟨p,other,g,fn,_,_,_,link,run⟩
    obtain ⟨_,eq⟩ := (link.result (numeric _ a)).mp run
    exact ⟨p,(Value.number.inj (Except.ok.inj eq)).symm,other⟩
  · rintro ⟨p,eq,other⟩
    let owner := {r with mathPolicy := p}
    obtain ⟨g,built,installed,_⟩ := install owner h next vacant bound free
    obtain ⟨fn,found,link⟩ := installed.lookup (initial := initial) (opts := opts)
      (host := host) (policy := policy) (methodOf a)
    exact ⟨p,other,g,fn,built,installed,found,link,
      (link.result (numeric owner a)).mpr ⟨rfl,congrArg (fun x => Except.ok (Value.number x)) eq.symm⟩⟩

end Ecma262.Runtime.MathAudit
