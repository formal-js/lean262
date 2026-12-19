import Ecma262.Runtime.InvariantAudit.Inherited
import Checks.InvariantCallable
import Checks.Constructors

namespace Checks.InheritedFunction
open Ecma262 Runtime Invariants InvariantAudit FunctionPrototype
open Runtime.InvariantAudit.Inherited
open TemplateAudit (Exact)
open RealmLayout RealmStages

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {h f : Heap} {i fn : ObjectId} {r : Realm} {op : Op} {c : Cell}

def change (c : Cell) (k : Key) (v : Value) : Cell :=
  {c with base := c.base.put k ⟨.data v true,true,true⟩}

def updated (h : Heap) (c : Cell) (i : ObjectId) (op : Op) (k : Key) (v : Value) :=
  if op = .hasInstance then h else h.set i (change c k v)

def events (h f : Heap) (i : ObjectId) (op : Op) (k : Key) (fn : ObjectId) (v : Value) :
    List Invocation :=
  [⟨h,h,normal i (.has k) true⟩,⟨h,h,normal i (.get k (.object i)) (.object fn)⟩,
   ⟨h,f,normal i (.set k v (.object i)) (decide (op ≠ .hasInstance))⟩,
   ⟨f,f,normal i (.own k) (if op = .hasInstance then none else some ⟨.data v true,true,true⟩)⟩]

private theorem observed {α : Type} {m : Method α} {x : α}
    (live : h.objects i = some c) (has : hasMethod c m = true) (ess : essential m = true)
    (typed : wellTyped h m) (exactly : Exact (ecmaDispatch r) h (invoke i m) f x) :
    realized r (ecmaDispatch r) ⟨h,f,normal i m x⟩ :=
  ⟨⟨ess,⟨_,live,has⟩,Runs.expose_normal _ exactly.run⟩,typed⟩

/-- The four writable Function.prototype methods create a shadowing
data property. The @@hasInstance write is rejected and the method
remains inherited. All four observations use actual method dispatch. -/
theorem shadow_history (ins : Installed r h) (link : Link r h op fn)
    (targets : Targets {} (· = i) h) (atI : OrdinaryAt (ecmaDispatch r) h i c)
    (proto : c.base.prototype = some r.functionProto) (ext : c.base.extensible = true)
    (miss : c.base.own (op.key r) = none) (v : Value) :
    let final := updated h c i op (op.key r) v
    let trace := events h final i op (op.key r) fn v
    Trace r (ecmaDispatch r) (fun _ => False) h trace final ∧
      Inherited.Result (ecmaDispatch r) initial h trace final := by
  intro final trace
  have path := installed ins link atI proto miss
  obtain ⟨read,present⟩ := inherited_method ins link atI proto miss (.object i)
  have writes : Exact (ecmaDispatch r) h (invoke i (.set (op.key r) v (.object i)))
      final (decide (op ≠ .hasInstance)) := by
    have work := shadow ins link atI proto miss v
    by_cases lock : op = .hasInstance
    · simpa [lock,final,updated,saved] using work
    simp only [lock,↓reduceIte,Ordinary.defineOwnProperty,miss,Descriptor.validate,ext] at work
    simp only [final,updated,lock,↓reduceIte,ne_eq,not_false_eq_true,decide_true]
    exact work
  have own : realized r (ecmaDispatch r)
      ⟨final,final,normal i (.own (op.key r))
        (if op = .hasInstance then none else some ⟨.data v true,true,true⟩)⟩ := by
    by_cases lock : op = .hasInstance
    · simp only [final,updated,lock,↓reduceIte]
      have old := atI.own (op.key r)
      rw [miss,lock] at old
      exact observed atI.live rfl rfl True.intro old
    have live : final.objects i = some (change c (op.key r) v) := by
      simp [final,updated,lock,Heap.set]
    have target : OrdinaryAt (ecmaDispatch r) final i (change c (op.key r) v) :=
      .of_kind live ((targets.atObject rfl atI.live).1.update _)
    have desc := target.own (op.key r)
    simp only [change,Ordinary.put,↓reduceIte] at desc
    rw [ite_eq_right lock]
    exact observed live rfl rfl True.intro desc
  have exec : Trace r (ecmaDispatch r) (fun _ => False) h trace final :=
    .cons (.inl (observed (m := .has (op.key r)) atI.live rfl rfl True.intro present))
      (.cons (.inl (observed (m := .get (op.key r) (.object i)) atI.live rfl rfl True.intro read))
        (.cons (.inl (observed (m := .set (op.key r) v (.object i)) atI.live rfl rfl True.intro writes)) (.cons (.inl own) .nil)))
  refine ⟨exec,(Inherited.ecma_histories targets exec ?_).1⟩
  intro step mem
  simp only [trace,events,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact ⟨rfl,⟨_,path⟩,fun no => (no True.intro).elim⟩
  · exact ⟨rfl,⟨_,path,True.intro⟩,fun no => (no True.intro).elim⟩
  · exact ⟨rfl,⟨⟨_,atI⟩,_,path,True.intro⟩,fun no => (no True.intro).elim⟩
  exact ⟨rfl,True.intro,fun no => (no True.intro).elim⟩


open Checks.InvariantCallable (tree src code)
open Runtime.FunctionDefinitionAudit

def arrow : OrdinaryFunctionSyntax :=
  {source := Grammar.sourceText src,params := tree.children[0]?.getD tree,
    body := tree.children[2]?.getD tree,strict := true}

def make (r : Realm) := ordinaryFunctionCreate r.functionProto arrow.source arrow.params
  arrow.body true true r.globalEnv none false (some []) {}

def start (r : Realm) (h : Heap) : Heap := {h with contexts := {realm := r} :: h.contexts}

theorem compiled (r : Realm) (h : Heap) :
    compileFunction r (slots (start r h) {realm := r} arrow true r.globalEnv none) {} = .ok code := by
  rfl

/-- Reach a real installed Function.prototype from the empty heap,
then create a fresh function in a new execution context. For each of
the five prototype methods, run the four-event history above from
that same post-creation heap. -/
theorem startup (p : Policies) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ∃ i f c, Runs (ecmaDispatch r) (start r b.heap) (make r) f (.ok i) ∧
        f.objects i = some c ∧ c.base.prototype = some r.functionProto ∧
        MethodTable r {} (ecmaDispatch r) f i c (fun _ => False) ∧
        ∀ op : Op, ∃ fn, Link r f op fn ∧ ∀ v,
          let last := updated f c i op (op.key r) v
          let trace := events f last i op (op.key r) fn v
          Trace r (ecmaDispatch r) (fun _ => False) f trace last ∧
            Inherited.Result (ecmaDispatch r) initial f trace last := by
  intro r
  obtain ⟨a,b,startup,_,ins,_⟩ := Checks.Constructors.methods p
  let i : ObjectId := ⟨b.next⟩
  let ctx : ExecutionContext := {realm := r}
  let h := start r b.heap
  have entered : Installed r h := extend_installation (h := b.heap) (fun _ _ live => live) ins
  have top : h.contexts.head? = some ctx := rfl
  let f := FunctionDefinitionAudit.created h ctx arrow r.functionProto true r.globalEnv none i
  have spawned : Runs (ecmaDispatch r) h (make r) f (.ok i) :=
    (create_iff top arrow r.functionProto true r.globalEnv none).mpr
      ⟨i,startup.free i (Nat.le_refl _),rfl,rfl⟩
  obtain ⟨installed,targets,c,atI,proto,missing⟩ :=
    Inherited.created top entered arrow true r.globalEnv none (compiled r b.heap) spawned
  have same := Option.some.inj (atI.live.symm.trans
    (created_get h ctx arrow r.functionProto true r.globalEnv none i))
  have extensible : c.base.extensible = true := by rw [same];rfl
  refine ⟨a,b,startup,i,f,c,spawned,atI.live,proto,
    Callable.table atI.live (targets.atObject rfl atI.live).1,?_⟩
  intro op
  obtain ⟨fn,link⟩ := installed.methods op
  exact ⟨fn,link,shadow_history installed link targets atI proto extensible (missing op)⟩


def program (r : Realm) (op : Op) (v : Value) :
    Program (Bool × Value × Bool × Option Property) :=
  withContext {realm := r} do
    let obj ← make r
    let k := op.key r
    let member ← invoke obj (.has k)
    let inherited ← invoke obj (.get k (.object obj))
    let success ← invoke obj (.set k v (.object obj))
    let desc ← invoke obj (.own k)
    return (member,inherited,success,desc)

private theorem unpack {step : Invocation} {tail : List Invocation}
    (exec : Trace r (ecmaDispatch r) (fun _ => False) h (step :: tail) last) :
    realized r (ecmaDispatch r) step ∧
      Trace r (ecmaDispatch r) (fun _ => False) step.after tail last := by
  cases exec with
  | cons head rest => exact ⟨head.resolve_right id,rest⟩

private theorem first {m : Method α} {x : α} {tail : List Invocation}
    (exec : Trace r (ecmaDispatch r) (fun _ => False) h
      (⟨h,f,normal i m x⟩ :: tail) last) :
    Runs (ecmaDispatch r) h (invoke i m) f (.ok x) ∧
      Trace r (ecmaDispatch r) (fun _ => False) f tail last := by
  obtain ⟨head,rest⟩ := unpack exec
  obtain ⟨_,_,run⟩ := head.1
  exact ⟨BufferConstructors.exposed_ok.mp run,rest⟩

/-- One program from the actual startup checkpoint, with the
intermediate invocation history checked and caller stack restored. -/
theorem execution (p : Policies) (op : Op) (v : Value) :
    let r := realm p
    ∃ a b : State, Bootstrapped r Checks.RealmLayout.empty {} .concurrent a b ∧
      ∃ i f last fn, Link r f op fn ∧
        Inherited.Result (ecmaDispatch r) initial f
          (events f last i op (op.key r) fn v) last ∧
        Runs (ecmaDispatch r) b.heap (program r op v)
          {last with contexts := b.heap.contexts}
          (.ok (true,.object fn,decide (op ≠ .hasInstance),
            if op = .hasInstance then none else some ⟨.data v true,true,true⟩)) := by
  intro r
  obtain ⟨a,b,boot,i,f,c,made,_,_,_,methods⟩ := startup p
  obtain ⟨fn,link,replay⟩ := methods op
  obtain ⟨trace,proof⟩ := replay v
  obtain ⟨has,trace⟩ := first trace
  obtain ⟨get,trace⟩ := first trace
  obtain ⟨set,trace⟩ := first trace
  obtain ⟨own,_⟩ := first trace
  refine ⟨a,b,boot,i,f,_,fn,link,proof,?_⟩
  unfold program
  apply withContext_restores
  apply Runs.bind_normal made
  apply Runs.bind_normal has
  apply Runs.bind_normal get
  apply Runs.bind_normal set
  exact Runs.bind_normal own .done


def selfDescriptor (i : ObjectId) : Descriptor := {fields := .accessor (some (some i)) none}
def selfGetter (i : ObjectId) : Property := ⟨.accessor (some i) none,false,false⟩

/-- A non-configurable property can refer back to the function being
updated. The write must preserve its own callability before and after
the observed attempt to delete the property. -/
theorem self_accessor {k : Key} (targets : Targets {} (· = i) h)
    (live : h.objects i = some c) (active : c.callable = true)
    (ext : c.base.extensible = true) (miss : c.base.own k = none) :
    let f := h.set i {c with base := c.base.put k (selfGetter i)}
    let trace : List Invocation :=
      [⟨h,f,normal i (.defineOwn k (selfDescriptor i)) true⟩,
       ⟨f,f,normal i (.own k) (some (selfGetter i))⟩,⟨f,f,normal i (.delete k) false⟩,
       ⟨f,f,normal i (.own k) (some (selfGetter i))⟩]
    Trace r (ecmaDispatch r) (fun _ => False) h trace f ∧
      Inherited.Result (ecmaDispatch r) initial h trace f ∧ Targets {} (· = i) f := by
  intro f trace
  have kind := (targets.atObject rfl live).1
  have atI : OrdinaryAt (ecmaDispatch r) h i c := .of_kind live kind
  have typed : wellTyped h (.defineOwn k (selfDescriptor i)) :=
    ⟨(callable_some h i).mpr ⟨_,live,active⟩,callable_none _⟩
  have set : Exact (ecmaDispatch r) h (invoke i (.defineOwn k (selfDescriptor i))) f true := by
    have written := atI.define k (selfDescriptor i)
    simp only [Ordinary.defineOwnProperty,miss,Descriptor.validate,ext,↓reduceIte] at written
    exact written
  let cell := {c with base := c.base.put k (selfGetter i)}
  have after : f.objects i = some cell := Heap.get_set ..
  have updated : OrdinaryAt (ecmaDispatch r) f i cell := .of_kind after (kind.update _)
  have stored : cell.base.own k = some (selfGetter i) := by simp [cell,Ordinary.put]
  have own := updated.own k
  rw [stored] at own
  have retained : Exact (ecmaDispatch r) f (invoke i (.delete k)) f false := by
    intro last out
    rw [StringInstances.invoke_iff after (p := saveChange i cell (cell.base.delete k))
      (updated.methods (.delete k) True.intro)]
    simp only [Ordinary.delete,stored]
    exact ArrayInstances.done_iff
  have observation := observed (m := .own k) after rfl rfl True.intro own
  have exec : Trace r (ecmaDispatch r) (fun _ => False) h trace f :=
    .cons (.inl (observed (m := .defineOwn k (selfDescriptor i)) live rfl rfl typed set))
      (.cons (.inl observation) (.cons (.inl (observed (m := .delete k) after rfl rfl True.intro retained))
        (.cons (.inl observation) .nil)))
  refine ⟨exec,direct_histories targets exec ?_⟩
  intro step mem
  simp only [trace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> exact ⟨rfl,True.intro⟩

end Checks.InheritedFunction
