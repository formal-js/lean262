module

public import Ecma262.Runtime.AsyncFromSyncAudit.Dispatch
public import Ecma262.Runtime.ContainerIterators.Prototypes

@[expose] public section

namespace Ecma262.Runtime.AsyncFromSyncAudit
open StandardObjects RealmStages
set_option maxRecDepth 8192
set_option exponentiation.threshold 2100
set_option maxHeartbeats 2600000

def base (r : Realm) : Cell := {base := Ordinary.create (some r.asyncIteratorProto)}
def wrapper (r : Realm) (it : IteratorRecord) : Cell :=
  {base := Ordinary.create (some r.asyncFromSyncIteratorProto), syncIterator := some it}

def Op.id (n : Nat) : Op → ObjectId
  | .next => ⟨n⟩
  | .stop => ⟨n+1⟩
  | .interrupt => ⟨n+2⟩

def Op.code (r : Realm) (op : Op) :=
  builtFunction r (.asyncIterator op.method) r.functionProto 0 op.name op.name

def proto (r : Realm) (n : Nat) :=
  addMethod (addMethod (addMethod (base r) n (lit "next")) (n+1) (lit "return")) (n+2) (lit "throw")

def rows : List MethodRow :=
  [(lit "next",0,.asyncIterator .next),(lit "return",0,.asyncIterator .returnValue),
   (lit "throw",0,.asyncIterator .throwValue)]

def complete (r : Realm) : Program Unit := do
  Program.issue (.newIntrinsic r.asyncFromSyncIteratorProto (base r))
  installMethods r r.asyncFromSyncIteratorProto rows

theorem suffix (r : Realm) :
    ContainerIterators.Family.Ends (complete r) (installAsyncIterator r) := by
  simp only [installAsyncIterator,Bind.bind]
  repeat first | exact .here | (apply ContainerIterators.Family.Ends.before;intro)

structure Installed (r : Realm) (h : Heap) (n : Nat) : Prop where
  prototype : h.objects r.asyncFromSyncIteratorProto = some (proto r n)
  methods : ∀ op : Op, h.objects (op.id n) = some (op.code r)

variable {h f : Heap} {r caller : Realm} {n : Nat} {g obj : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {it : IteratorRecord}

theorem properties (r : Realm) (n : Nat) :
    let p := proto r n
    p.flavor = .ordinary ∧ p.base.prototype = some r.asyncIteratorProto ∧
    p.base.order = [key "next",key "return",key "throw"] ∧
    p.base.own (key "constructor") = none ∧ Intrinsic.AsyncFromSyncIteratorPrototype.globalName = none ∧
    ∀ op : Op, p.base.own (.str op.name) = some ⟨.data (.object (op.id n)) true,false,true⟩ ∧
      (op.code r).constructor = false ∧ (op.code r).base.own lengthKey = some (metadata (.number .zero)) := by
  intro p
  refine ⟨rfl,rfl,rfl,rfl,by decide,?_⟩
  intro op
  cases op <;> exact ⟨rfl,rfl,rfl⟩

theorem Installed.code (p : Installed r h n) (op : Op) :
    PromiseAudit.Code r h (op.id n) (.asyncIterator op.method) :=
  ⟨_,p.methods op,rfl,rfl,rfl⟩

theorem Installed.preserve (p : Installed r h n) (kept : PromiseAudit.States.Extends h f) :
    Installed r f n := ⟨kept.1 _ _ p.prototype,fun op => kept.1 _ _ (p.methods op)⟩

theorem install (r : Realm) (vacant : h.objects r.asyncFromSyncIteratorProto = none)
    (below : r.asyncFromSyncIteratorProto.id < n) (clear : Clear ⟨h,n⟩) :
    ∃ f, Runs (stageDispatch r) h (complete r) f (.ok ()) ∧ Installed r f n ∧
      PromiseAudit.States.Extends h f ∧ Clear ⟨f,n+3⟩ ∧ f.promiseRecords = h.promiseRecords ∧
      f.contexts = h.contexts ∧ f.promiseJobs = h.promiseJobs := by
  let o := r.asyncFromSyncIteratorProto
  let start := h.set o (base r)
  let final := methodWrites r start o (base r) n rows
  have space : Unused start n rows.length := by
    intro j lo _
    have ne : ObjectId.mk j ≠ o := by unfold o;intro eq;rw [←eq] at below;exact Nat.not_le_of_gt below lo
    exact (h.get_other _ _ _ ne).trans (clear _ lo)
  have run : Runs (stageDispatch r) start (installMethods r o rows) final (.ok ()) :=
    methods_success _ _ _ _ _ _ (h.get_set _ _) ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩ (by decide)
      (by intros;rfl) space
  have other (z : ObjectId) (diff : z ≠ o) (a : z ≠ ⟨n⟩) (b : z ≠ ⟨n+1⟩) (c : z ≠ ⟨n+2⟩) :
      final.objects z = h.objects z := by
    simp only [final,start,rows,methodWrites,initialized,Heap.get_other _ _ _ _ diff,
      Heap.get_other _ _ _ _ a,Heap.get_other _ _ _ _ b,Heap.get_other _ _ _ _ c]
  refine ⟨final,.step (.intrinsic vacant) run,⟨Heap.get_set _ _ _,?_⟩,⟨?_,fun _ _ x => x⟩,?_,rfl,rfl,rfl⟩
  · intro op
    have diff : op.id n ≠ o := by
      have hi : n ≤ (op.id n).id := by cases op <;> simp [Op.id]
      intro eq;rw [eq] at hi;exact Nat.not_le_of_gt below hi
    have ab : ObjectId.mk n ≠ ⟨n+1⟩ := by simp
    have ac : ObjectId.mk n ≠ ⟨n+2⟩ := by simp
    have bc : ObjectId.mk (n+1) ≠ ⟨n+2⟩ := by simp
    cases op <;> simp only [Op.id] at diff ⊢ <;>
      simp only [final,rows,methodWrites,initialized,Heap.get_other _ _ _ _ diff,
        Heap.get_other _ _ _ _ ab,Heap.get_other _ _ _ _ ac,Heap.get_other _ _ _ _ bc,Heap.get_set] <;> rfl
  · intro z c live
    exact (other _ (ContainerIterators.decidedFresh vacant live)
      (ContainerIterators.decidedFresh (clear ⟨n⟩ (by simp)) live)
      (ContainerIterators.decidedFresh (clear ⟨n+1⟩ (by simp)) live)
      (ContainerIterators.decidedFresh (clear ⟨n+2⟩ (by simp)) live)).trans live
  · intro z high
    change n+3 ≤ z.id at high
    rw [other _ (by unfold o;intro eq;rw [eq] at high;omega)
      (by intro eq;subst z;simp at high <;> omega) (by intro eq;subst z;simp at high <;> omega)
      (by intro eq;subst z;simp at high <;> omega)]
    exact clear _ (show n ≤ z.id by omega)

theorem inherited (p : Installed r h n) (found : h.objects g = some (wrapper r it)) (op : Op) :
    Runs (ecmaDispatch caller opts host policy) h (get g (.str op.name)) h (.ok (.object (op.id n))) := by
  let k := Key.str op.name
  refine .step (.invoke found (body := ordinaryGet g k (.object g)) rfl ?_) .done
  refine .step (.invoke found (body := .done none) rfl .done) ?_
  refine .step (.invoke found (body := .done (some r.asyncFromSyncIteratorProto)) rfl .done) ?_
  refine .step (.invoke p.prototype (body := ordinaryGet r.asyncFromSyncIteratorProto k (.object g))
    rfl ?_) .done
  cases op <;> exact .step (.invoke p.prototype (body := .done ((proto r n).base.own _)) rfl .done) .done

theorem create (p : Installed r h n) (free : h.objects g = none) (it : IteratorRecord) :
    let f := h.set g (wrapper r it)
    Runs (ecmaDispatch caller opts host policy) h (createAsyncFromSyncIterator r it)
      f (.ok ⟨g,.object ⟨n⟩,false⟩) ∧ Installed r f n ∧ f.objects g = some (wrapper r it) := by
  intro f
  have keep := p.preserve (PromiseAudit.States.Extends.add free (wrapper r it))
  have live := h.get_set g (wrapper r it)
  refine ⟨?_,keep,live⟩
  unfold createAsyncFromSyncIterator
  apply Runs.bind_normal (show Runs (ecmaDispatch caller opts host policy) h (alloc (wrapper r it)) f
    (.ok g) from .step (.alloc free) .done)
  unfold getIteratorDirect
  exact Runs.bind_normal (inherited keep live .next) .done

end Ecma262.Runtime.AsyncFromSyncAudit
