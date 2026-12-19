module

public import Ecma262.Runtime.FundamentalConstructors.Dispatch
public import Ecma262.Runtime.History

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FundamentalConstructors

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h mid final : Heap} {k : Kind} {o : ObjectId}
  {δ : Dispatch} {target : ObjectId} {args : List Value}

def entered (h : Heap) (r : Realm) (k : Kind) : Heap :=
  {h with contexts := {realm := r,function := some (k.ctor r)} :: h.contexts}

theorem Installed.entered (installed : Installed r h k) :
    Installed r (FundamentalConstructors.entered h r k) k := by
  obtain ⟨c,found,realm,flavor,props⟩ := installed.present
  exact ⟨c,found,realm,flavor,props⟩

theorem Installed.normal_new {nt : Option ObjectId} (installed : Installed r h k)
    (run : Runs (ecmaDispatch initial opts host policy) (FundamentalConstructors.entered h r k)
      (onNew k r args (nt.getD (k.ctor r)) opts) final (.ok o)) :
    Runs (ecmaDispatch initial opts host policy) h (Runtime.construct (k.ctor r) args nt)
      {final with contexts := h.contexts} (.ok o) :=
  installed.construct.mpr (withContext_restores _ _ _ _ _ _ (Runs.expose_normal r run))

theorem Installed.normal_call (installed : Installed r h k)
    (run : Runs (ecmaDispatch initial opts host policy) (FundamentalConstructors.entered h r k)
      (onCall k r args opts) final (.ok value)) :
    Runs (ecmaDispatch initial opts host policy) h (invoke (k.ctor r) (.call recv args))
      {final with contexts := h.contexts} (.ok value) :=
  installed.invokeCall.mpr (withContext_restores _ _ _ _ _ _ (Runs.expose_normal r run))

theorem direct_object (r : Realm) (args : List Value) (opts : ScriptSyntax.Options) :
    onCall .object r args opts =
      objectResult (onNew .object r args r.objectConstructor opts) := by
  simp [onCall,onNew]

theorem nullish (arg : argument args 0 = .undefined ∨ argument args 0 = .null) :
    Runs δ h (onNew .object r args r.objectConstructor opts) final (.ok o) ↔
      h.objects o = none ∧ final = h.set o (ordinaryWithSlots (some r.objectProto) []) := by
  simp only [onNew,direct,arg,ne_eq,not_true_eq_false,ite_false,ite_true]
  exact Instances.alloc_iff

theorem convert (nonnull : argument args 0 ≠ .undefined) (defined : argument args 0 ≠ .null) :
    onNew .object r args r.objectConstructor opts = toObject r (argument args 0) := by
  simp [onNew,direct,nonnull,defined]

/-- Counterexample to the unrestricted introductory prose in
sec-object-constructor. Step 3 of sec-object-value returns the existing
identity. Neither call nor construction changes even the context stack. -/
theorem existing (installed : Installed r h .object) (o : ObjectId)
    (rest : List Value) (recv : Value) :
    let d := ecmaDispatch initial opts host policy
    Runs d h (construct r.objectConstructor (.object o :: rest)) h (.ok o) ∧
    Runs d h (invoke r.objectConstructor (.call recv (.object o :: rest))) h (.ok (.object o)) := by
  intro d
  have directRun : Runs d (entered h r .object)
      (onNew .object r (.object o :: rest) r.objectConstructor opts) (entered h r .object) (.ok o) := by
    rw [convert (by simp [argument]) (by simp [argument])]
    exact .done
  refine ⟨installed.normal_new (nt := none) (final := entered h r .object) directRun,installed.normal_call
    (final := entered h r .object) ?_⟩
  rw [direct_object]
  exact Runs.bind_normal directRun .done

/-- A derived Object constructor ignores even an object argument. Its
prototype lookup can invoke user code, so freshness is tested in the
post-lookup heap. -/
theorem derived (different : target ≠ r.objectConstructor) :
    Runs δ h (onNew .object r args target opts) final (.ok o) ↔
    ∃ after proto, Runs δ h (getPrototypeFromConstructor r target Realm.objectProto)
      after (.ok proto) ∧ after.objects o = none ∧
      final = after.set o (ordinaryWithSlots (some proto) []) := by
  simp only [onNew,ite_eq_left different]
  exact Instances.constructor_iff

theorem boolean_call (installed : Installed r h .boolean) (recv : Value) (args : List Value) :
    Runs (ecmaDispatch initial opts host policy) h (invoke r.booleanConstructor (.call recv args)) h
      (.ok (.boolean ((argument args 0).toBoolean r.options.web))) :=
  installed.normal_call (args := args) (final := entered h r .boolean) .done

def booleanHeap (h : Heap) (o proto : ObjectId) (b : Bool) : Heap :=
  (h.set o (ordinaryWithSlots (some proto) ["BooleanData"])).set o
    (Instances.wrapper proto (.boolean b))

theorem boolean_new (installed : Installed r h .boolean)
    (nt : Option ObjectId) (args : List Value)
    (inherits : Runs (ecmaDispatch initial opts host policy) (entered h r .boolean)
      (getPrototypeFromConstructor r (nt.getD r.booleanConstructor) Realm.booleanProto) mid (.ok proto))
    (free : mid.objects o = none) :
    let b := (argument args 0).toBoolean r.options.web
    let after := {booleanHeap mid o proto b with contexts := h.contexts}
    Runs (ecmaDispatch initial opts host policy) h (construct r.booleanConstructor args nt) after
        (.ok o) ∧
    after.objects o = some (Instances.wrapper proto (.boolean b)) ∧
    Runs δ after (thisBooleanValue (.object o)) after (.ok b) := by
  intro b after
  refine ⟨installed.normal_new (args := args) (nt := nt)
    (Instances.boxed_with_prototype (.boolean b) inherits free),Heap.get_set ..,?_⟩
  exact .step (.read (Heap.get_set ..)) .done

theorem boolean_direct (installed : Installed r h .boolean) (free : h.objects o = none)
    (args : List Value) :
    let b := (argument args 0).toBoolean r.options.web
    Runs (ecmaDispatch initial opts host policy) h (construct r.booleanConstructor args)
      (booleanHeap h o r.booleanProto b) (.ok o) :=
  (boolean_new (δ := ecmaDispatch r) installed none args
    (installed.entered.target _ _) free).1

/-- The internal type fault is exposed as a fresh TypeError in the
constructor's realm. This holds for direct construction and super(),
with arbitrary arguments and no description conversion. -/
theorem symbol_new (installed : Installed r h .symbol) (free : h.objects o = none)
    (args : List Value) (nt : Option ObjectId) :
    Runs (ecmaDispatch initial opts host policy) h (construct r.symbolConstructor args nt)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  apply installed.construct.mpr
  exact withContext_restores _ h ( (entered h r .symbol).set o
    (errorCell (r.errorProto (.native .typeError)))) _ _ _
    (Runs.expose_fault r (kind := .typeError) .done free)

/-- If the first argument is undefined, no conversion is performed.
Otherwise ToString may itself call user code, throw or allocate symbols. -/
def description (r : Realm) (v : Value) : Program (Option JSString) :=
  if v = .undefined then pure none else some <$> interpret (toJSString r.options v)

private def SymbolEffect (h final : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.newSymbol desc,out =>
    ∃ s, h.freshSymbol s ∧ final = h.addSymbol s desc ∧ out = .ok s
  | _,_,_ => True

private theorem issued {cmd : Command α} (e : Executes δ h cmd final out) :
    SymbolEffect h final cmd out := by
  cases e <;> try exact True.intro
  case newSymbol fresh => exact ⟨_,fresh,rfl,rfl⟩

theorem symbol_cases :
    Runs δ h (onCall .symbol r args opts) final out ↔
    (∃ after desc s, Runs δ h (description r (argument args 0)) after (.ok desc) ∧
      after.freshSymbol s ∧ final = after.addSymbol s desc ∧ out = .ok (.symbol s)) ∨
    (∃ err, Runs δ h (description r (argument args 0)) final (.error err) ∧ out = .error err) := by
  have equation : onCall .symbol r args opts = Program.bind (description r (argument args 0))
      (fun d => do return .symbol (← Program.issue (.newSymbol d))) := by
    simp only [onCall,symbolConstructor,description,Bind.bind]
    split <;> rfl
  rw [equation,Conventions.question_iff]
  apply or_congr_left
  constructor
  · rintro ⟨after,desc,converted,allocated⟩
    cases allocated with
    | step cmd ret =>
      obtain ⟨s,fresh,rfl,rfl⟩ := issued cmd
      cases ret
      exact ⟨_,_,s,converted,fresh,rfl,rfl⟩
  · rintro ⟨_,_,_,converted,fresh,rfl,rfl⟩
    exact ⟨_,_,converted,.step (.newSymbol fresh) .done⟩

theorem fresh_symbol {s : SymbolId}
    (made : Runs δ h (onCall .symbol r args opts) final (.ok (.symbol s))) :
    h.symbolAllocated s = false ∧ final.symbolAllocated s = true ∧
    ∃ after desc, Runs δ h (description r (argument args 0)) after (.ok desc) ∧
      final.symbolDescriptions s = desc ∧ final.registry = after.registry := by
  rcases symbol_cases.mp made with ⟨after,desc,_,run,fresh,rfl,eq⟩|⟨_,_,bad⟩
  · cases eq
    refine ⟨?_,by simp [Heap.addSymbol],after,desc,run,by simp [Heap.addSymbol],rfl⟩
    cases used : h.symbolAllocated s with
    | false => rfl
    | true =>
      have now : after.symbolAllocated s = true := (run.history.symbols s used).1
      rw [fresh.1] at now
      contradiction
  · contradiction

theorem symbols_differ {s t : SymbolId} {p : Program α}
    (one : Runs δ h (onCall .symbol r args opts) mid (.ok (.symbol s)))
    (later : Runs δ mid p next result)
    (two : Runs δ next (onCall .symbol realm args' opts') final (.ok (.symbol t))) :
    s ≠ t := by
  rintro rfl
  have used : next.symbolAllocated s = true :=
    (later.history.symbols s (fresh_symbol one).2.1).1
  rw [(fresh_symbol two).1] at used
  contradiction

end Ecma262.Runtime.FundamentalConstructors
