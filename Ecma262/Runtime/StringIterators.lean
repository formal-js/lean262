module

public import Ecma262.Runtime.StringIterators.Lookup

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringIterators
open ContainerIterators RealmStages
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

/-- A segment of an initialization and execution trace. The anonymous
functions, string wrapper, iterator and result objects use distinct
fresh addresses. The installed functions are discovered by GetIterator
on the primitive string, including GetV and the inherited next lookup. -/
def Session (r : Realm) (h : Heap) (c : Cell) (n : Nat) (s : JSString) (words : List JSString) :=
  let δ := stageDispatch r
  let fn : ObjectId := ⟨n+1⟩
  let g : ObjectId := ⟨n+3⟩
  let last : ObjectId := ⟨n+4+words.length+1⟩
  ∃ ready initial f final,
    Runs δ h (complete r) ready (.ok ()) ∧ InstalledPair r ready c ⟨n⟩ fn ∧
    Runs δ ready (getSyncIterator r (.string s)) initial (.ok ⟨g,.object fn,false⟩) ∧
    Walk δ r r fn g (n+4) initial words f ∧ Finished r f g ∧
    Runs δ f (call (.object fn) (.object g) []) final (.ok (.object last)) ∧
    final.objects last = some (Enumeration.hasDone r .undefined true) ∧ Finished r final g ∧
    final.contexts = ready.contexts

private theorem diff {a b : Nat} (lt : a < b) : ObjectId.mk a ≠ ⟨b⟩ := by
  intro eq
  cases eq
  exact Nat.lt_irrefl _ lt

theorem installed (r : Realm) {h : Heap} {c : Cell} {n : Nat}
    (source : h.objects r.stringProto = some c) (ext : c.base.extensible = true)
    (flavor : c.flavor = .string JSString.empty) (plain : c.typedArray = none)
    (absent : c.base.own (.sym r.iteratorSymbol) = none)
    (iter : h.objects r.stringIteratorProto = some (Family.base r))
    (space : Space h n) (clean : h.generators ⟨n+3⟩ = none) (s : JSString) :
    Session r h c n s ((UTF16.stringToCodePoints s).map chunk) := by
  let fn : ObjectId := ⟨n+1⟩
  let box : ObjectId := ⟨n+2⟩
  let g : ObjectId := ⟨n+3⟩
  let svc : Host := {agentSignifier := r.agentSignifier}
  obtain ⟨ready,run,p,frames,other⟩ := install (ctor := ⟨n⟩) (id := fn) r source ext flavor plain
    absent iter (space _ (by omega)) (space _ (by omega)) (diff (by omega))
  have room : Space ready (n+2) := by
    intro j late
    have free := space j (by omega)
    exact (other _ (decidedFresh free source).symm (decidedFresh free iter).symm
      (diff (by omega)).symm (diff (by omega)).symm).trans free
  obtain ⟨obtainIter,active,both⟩ := acquire (caller := r) (opts := {}) (host := svc) (policy := some StableSort.policy)
    (box := box) (g := g) p flavor plain s (room _ (by omega)) (room _ (by omega))
    (diff (by omega)).symm (frames ▸ clean)
  let mid := boxed r s ready box
  have rest : Space (created r s mid g) (n+4) := by
    intro j late
    have offBox : ObjectId.mk j ≠ box := (diff (by omega)).symm
    have offIter : ObjectId.mk j ≠ g := (diff (by omega)).symm
    exact (mid.get_other _ _ _ offIter).trans
      ((ready.get_other _ _ _ offBox).trans (room _ (by omega)))
  have sep : fn ≠ g := diff (by omega)
  obtain ⟨f,walk,done,same,stack,left⟩ := drive (caller := r) (opts := {}) (host := svc) (policy := some StableSort.policy)
    both.methods.2 active sep rest (traversal s).1
  obtain ⟨repeatRun,finished,result⟩ := again (caller := r) (opts := {}) (host := svc) (policy := some StableSort.policy)
    (retained same sep both.methods.2) done (left _ (Nat.le_refl _)) []
  exact ⟨ready,_,f,_,run,p,obtainIter,walk,done,repeatRun,result,finished,stack⟩

/-- No host choice about exposing SharedArrayBuffer adds a named
String Iterator constructor. Its prototype is not a global binding. -/
theorem no_named_constructor (r : Realm) (access : SharedAccess) :
    lit "StringIterator" ∉ (globalConstructors r access).map Prod.fst ∧
    Intrinsic.StringIteratorPrototype.globalName = none := by
  refine ⟨?_,by decide⟩
  let name := fun i : Intrinsic => lit i.name (by cases i <;> decide)
  have absent : lit "StringIterator" ∉ Intrinsic.constructors.map name := by
    unfold name
    decide
  rw [globalConstructors,List.map_map]
  change lit "StringIterator" ∉ access.bindings.map name
  unfold SharedAccess.bindings
  split
  · exact absent
  · intro mem
    obtain ⟨i,atEntry,eq⟩ := List.mem_map.mp mem
    exact absent (List.mem_map.mpr ⟨i,(List.mem_filter.mp atEntry).1,eq⟩)

end Ecma262.Runtime.StringIterators
