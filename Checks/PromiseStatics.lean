import Ecma262.Runtime.PromiseStatics

namespace Ecma262.Runtime.PromiseStatics.Checks
open ReferenceRecords
open PromiseAudit (Record store close)
open WeakConstructors (enter)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r : Realm} {h : Heap} {obj idCtor exec box err : ObjectId} {id : RecordId}

/-- The host constructor calls the actual supplied executor with itself
as both resolve and reject. It returns itself, an ordinary language
object without the Promise brand. A direct call throws null. -/
def custom : Cell :=
  {base := Ordinary.create none,callable := true,constructor := true,flavor := .hostExotic}

def invokeExecutor (self : ObjectId) (args : List Value) : Program ObjectId := do
  let _ ← call (argument args 0) .undefined [.object self,.object self]
  return self

def fixture : Host where
  methods := fun _ self _ op => match op with
    | .construct args _ => some (invokeExecutor self args)
    | .call .. => some (.fail (.thrown .null))
    | op => ordinaryBody self custom op

local notation "dispatch" => ecmaDispatch r {} fixture

def made (r : Realm) (h : Heap) (ctor exec : ObjectId) (id : RecordId) : Heap :=
  store (close (store h id (.executor .undefined .undefined)) r exec (.executor id) 2)
    id (.executor (.object ctor) (.object ctor))

theorem supplied_by_fixture (live : h.objects idCtor = some custom) (free : h.objects exec = none)
    (empty : h.promiseRecords id = none) :
    Supplied dispatch r (.object idCtor) h (made r h idCtor exec id)
      ⟨idCtor,idCtor,idCtor⟩ := by
  let start := store h id (.executor .undefined .undefined)
  let allocated := close start r exec (.executor id) 2
  have ne : idCtor ≠ exec := by rintro rfl; rw [live] at free; contradiction
  have seen : allocated.objects idCtor = some custom :=
    (PromiseAudit.unchanged _ _ _ _ _ ne).trans live
  have clear : allocated.promiseRecords id = some (.executor .undefined .undefined) :=
    PromiseAudit.stored ..
  have callRun := PromiseAudit.call_executor (caller := r) (opts := {}) (host := fixture)
    (policy := none) (PromiseAudit.closure_entry (PromiseAudit.closed start r exec (.executor id) 2)).code
    clear (.object idCtor) (.object idCtor)
  refine ⟨idCtor,id,allocated,exec,rfl,⟨_,live,rfl⟩,empty,
    PromiseAudit.create_closure _ _ _ free,?_,PromiseAudit.stored ..,⟨_,seen,rfl⟩,⟨_,seen,rfl⟩⟩
  exact .step (.invoke seen (body := HostLayer.checked (invokeExecutor idCtor [.object exec])) rfl
    (HostLayer.checked_ok (Runs.bind_normal callRun .done))) .done

/-- Neither a branded result nor distinct callback identities are
required of a user-selected constructor. The returned container itself
is allocated after that constructor has run. -/
theorem aliases (ins : Record r h) (live : h.objects idCtor = some custom)
    (free : h.objects exec = none) (empty : h.promiseRecords id = none)
    (unused : h.objects box = none) (ne : box ≠ exec) :
    ∃ fn, Link r h .withResolvers fn ∧
    let cap : PromiseCapability := ⟨idCtor,idCtor,idCtor⟩
    let z := {result r (made r (enter h r fn) idCtor exec id) box cap with contexts := h.contexts}
    Runs dispatch h (publicCall r .withResolvers (.object idCtor) []) z (.ok (.object box)) ∧
    z.objects box = some (PromiseAudit.fields r cap) ∧ z.objects idCtor = some custom := by
  obtain ⟨fn,link⟩ := entry ins .withResolvers
  refine ⟨fn,link,?_⟩
  intro cap z
  have fresh : (made r (enter h r fn) idCtor exec id).objects box = none :=
    (PromiseAudit.unchanged _ _ _ _ _ ne).trans unused
  have generated := supplied_by_fixture (r := r) (h := enter h r fn) live free empty
  have diff : idCtor ≠ box := by rintro rfl; rw [live] at unused; contradiction
  have distinct : idCtor ≠ exec := by rintro rfl; rw [live] at free; contradiction
  exact ⟨public_resolvers (mid := made r (enter h r fn) idCtor exec id) ins fn link generated fresh,(properties r (made r (enter h r fn) idCtor exec id) box cap).1,
    (untouched (r := r) (h := made r (enter h r fn) idCtor exec id) (cap := cap) diff).trans
      ((PromiseAudit.unchanged _ _ _ _ _ distinct).trans live)⟩

/-- No callback is given. Its internal TypeError must be allocated
before the custom constructor runs. The constructor's reject method
then throws null, which supersedes that earlier exception. -/
theorem superseded (ins : Record r h) (live : h.objects idCtor = some custom)
    (free : h.objects exec = none) (empty : h.promiseRecords id = none)
    (space : h.objects err = none) (ne : exec ≠ err) :
    ∃ fn, Link r h .tryCall fn ∧
      let fault := errorCell (r.errorProto (.native .typeError))
      let initial := (enter h r fn).set err fault
      let z := {made r initial idCtor exec id with contexts := h.contexts}
      Runs dispatch h (publicCall r .tryCall (.object idCtor) []) z (.error (.thrown .null)) ∧
      z.objects err = some fault := by
  obtain ⟨fn,link⟩ := entry ins .tryCall
  refine ⟨fn,link,?_⟩
  intro fault initial z
  have diff : idCtor ≠ err := by rintro rfl; rw [live] at space; contradiction
  have distinct : idCtor ≠ exec := by rintro rfl; rw [live] at free; contradiction
  have here : initial.objects idCtor = some custom := (Heap.get_other _ _ _ _ diff).trans live
  have room : initial.objects exec = none := (Heap.get_other _ _ _ _ ne).trans free
  have ready := supplied_by_fixture (r := r) here room (id := id) empty
  let last := made r initial idCtor exec id
  have seen : last.objects idCtor = some custom :=
    (PromiseAudit.unchanged _ _ _ _ _ distinct).trans here
  have action : method dispatch idCtor (.call .undefined [.object err]) last last
      (.error (.thrown .null)) :=
    ⟨_,HostLayer.checked (.fail (.thrown .null)),seen,rfl,HostLayer.checked_iff.mpr ⟨.done,rfl⟩⟩
  refine ⟨(observed ins link).mpr ⟨last,last,.thrown .null,?_,⟨rfl,rfl⟩,rfl⟩,
    (PromiseAudit.unchanged _ _ _ _ _ ne.symm).trans (Heap.get_set ..)⟩
  exact ⟨enter h r fn,.error (.fault .typeError),⟨rfl,rfl⟩,
    .inl ⟨initial,err,⟨_,space,rfl,rfl⟩,.inr ⟨_,.inr ⟨_,_,_,ready,action,rfl⟩,rfl⟩⟩⟩

def branded (r : Realm) (ctor : ObjectId) : Cell :=
  {PromiseAudit.initial r.promiseProto with
    base := (Ordinary.create (some r.promiseProto)).put (key "constructor")
      ⟨.data (.object ctor) true,true,true⟩}

/-- A branded object can carry a non-constructor as its constructor
property. The standard Object callback returns its first argument,
so Promise.try and Promise.resolve both take the identity branch. -/
theorem identity_path (ins : Record r h)
    (objectCode : PromiseAudit.Code r h r.objectConstructor .objectCtor)
    (link : Link r h .resolve idCtor)
    (live : h.objects obj = some (branded r idCtor)) (more : List Value) :
    Runs (ecmaDispatch r) h (isConstructor (.object idCtor)) h (.ok false) ∧
    Runs (ecmaDispatch r) h (publicCall r .resolve (.object idCtor) [.object obj])
      h (.ok (.object obj)) ∧
    Runs (ecmaDispatch r) h (publicCall r .tryCall (.object idCtor)
      (.object r.objectConstructor :: .object obj :: more)) h (.ok (.object obj)) := by
  obtain ⟨fn,methodLink⟩ := entry ins .tryCall
  obtain ⟨_,present,_,_,_,off,_⟩ := link.2.live
  have read (id : ObjectId) : constructor (ecmaDispatch r) obj (enter h r id) (enter h r id)
      (.ok (.object idCtor)) :=
    by
      have current : (enter h r id).objects obj = some (branded r idCtor) := live
      rw [constructor,← run_invoke]
      exact (ProxyAudit.exact_data (k := key "constructor")
        (w := true) (e := true) (b := true) (v := .object idCtor)
        current ⟨rfl,fun _ => rfl⟩ rfl (.object obj)).run
  have run : Runs (ecmaDispatch r) (enter h r fn)
      (call (.object r.objectConstructor) .undefined (.object obj :: more)) (enter h r fn)
        (.ok (.object obj)) := by
    have also : PromiseAudit.Code r (enter h r fn) r.objectConstructor .objectCtor := ⟨objectCode.live⟩
    rw [also.call_iff]
    exact withContext_restores _ (enter h r fn) (enter (enter h r fn) r r.objectConstructor)
      _ _ _ (Runs.expose_normal r .done)
  refine ⟨.step (.read present) ?_,public_identity (final := enter h r idCtor) ins _ link live rfl (read idCtor),
    public_try_identity (final := enter h r fn) ins _ methodLink run live rfl (read fn)⟩
  simp only [Program.bind,off]
  exact .done

end Ecma262.Runtime.PromiseStatics.Checks
