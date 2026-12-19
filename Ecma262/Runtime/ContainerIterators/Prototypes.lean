module

public import Ecma262.Runtime.ContainerIterators.Step
public import Ecma262.Runtime.RealmStages.Errors

@[expose] public section

namespace Ecma262.Runtime.ContainerIterators
open RealmStages StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

inductive Family where
  | array | map | set

namespace Family

def proto : Family → Realm → ObjectId
  | .array => Realm.arrayIteratorProto
  | .map => Realm.mapIteratorProto
  | .set => Realm.setIteratorProto

def tag : Family → JSString
  | .array => lit "Array Iterator"
  | .map => lit "Map Iterator"
  | .set => lit "Set Iterator"

def code : Family → Builtin
  | .array => .arrayNext
  | .map => .mapNext
  | .set => .setNext

def installer : Family → Realm → Program Unit
  | .array => installArray
  | .map => installMap
  | .set => installSet

def complete (kind : Family) (r : Realm) : Program Unit := do
  installMethods r (kind.proto r) [(lit "next",0,kind.code)]
  installTag r (kind.proto r) kind.tag

inductive Ends (last : Program Unit) : Program Unit → Prop where
  | here : Ends last last
  | before (p : Program α) (k : α → Program Unit) (each : ∀ x, Ends last (k x)) :
      Ends last (Program.bind p k)

/-- The real installers end with these two writes. Any preceding
allocation of anonymous objects is reflected in the intermediate heap. -/
theorem suffix (kind : Family) (r : Realm) : Ends (kind.complete r) (kind.installer r) := by
  cases kind <;> simp only [installer,installArray,installMap,installSet,Bind.bind]
  all_goals repeat first | exact .here | (apply Ends.before; intro)

theorem last_stage {δ : Dispatch} {h f : Heap} {kind : Family} {r : Realm}
    (run : Runs δ h (kind.installer r) f (.ok ())) :
    ∃ prior, Runs δ prior (kind.complete r) f (.ok ()) := by
  have tail := suffix kind r
  generalize kind.installer r = p at run tail
  induction tail generalizing h with
  | here => exact ⟨_,run⟩
  | before p k _ ih =>
    rcases Conventions.question_iff.mp run with ⟨_,x,_,done⟩|⟨_,_,bad⟩
    · exact ih x done
    · contradiction

def base (r : Realm) : Cell := {base := Ordinary.create (some r.iteratorProto)}

theorem allocate (kind : Family) (r : Realm) {h : Heap} (ready : Ready h (initial r)) :
    let last := build r h (initial r)
    Runs (stageDispatch r) h (batch r (initial r)) last (.ok ()) ∧
    last.objects (kind.proto r) = some (base r) := by
  intro last
  refine ⟨batch_success _ _ _ ready,?_⟩
  refine inside r h _ ready.1 (.object (kind.proto r) (base r)) ?_
  cases kind <;> repeat first | exact .head _ | apply List.Mem.tail

def withNext (r : Realm) (id : ObjectId) := data (base r) (key "next") (.object id)
def tagged (kind : Family) (r : Realm) (id : ObjectId) :=
  data (withNext r id) (.sym r.tagSymbol) (.string kind.tag) false true

theorem properties (kind : Family) (r : Realm) (id : ObjectId) :
    let c := kind.tagged r id
    c.flavor = .ordinary ∧ c.base.prototype = some r.iteratorProto ∧
      c.base.own (key "next") = some ⟨.data (.object id) true,false,true⟩ ∧
      c.base.own (.sym r.tagSymbol) = some ⟨.data (.string kind.tag) false,false,true⟩ ∧
      c.base.own (key "constructor") = none ∧ c.base.order = [key "next",.sym r.tagSymbol] := by
  intro c
  exact ⟨rfl,rfl,rfl,by simp [c,tagged,data,Ordinary.put],rfl,rfl⟩

/-- Run the shared suffix from the allocation-stage prototype. Its own
next property is a fresh built-in of length zero. The tag is a distinct
data property and the prototype has no own constructor. -/
theorem install (kind : Family) (r : Realm) {h : Heap} {id : ObjectId}
    (atTarget : h.objects (kind.proto r) = some (base r)) (free : h.objects id = none) :
    ∃ f, Runs (stageDispatch r) h (kind.complete r) f (.ok ()) ∧
      f.objects (kind.proto r) = some (kind.tagged r id) ∧
      f.objects id = some (builtFunction r kind.code r.functionProto 0 (lit "next") (lit "next")) ∧
      Installed f id r kind.code := by
  let p := kind.proto r
  let op := kind.code
  let mid := methodWrites r h p (base r) id.id [(lit "next",0,op)]
  have distinct := decidedFresh free atTarget
  have first : Runs (stageDispatch r) h (installMethods r p [(lit "next",0,op)]) mid (.ok ()) := by
    refine methods_success _ _ _ _ _ _ atTarget ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩ (by simp) (by intros;rfl) ?_
    intro j lo hi
    have eq : j = id.id := by simp at hi;omega
    rw [eq];exact free
  have seen : mid.objects p = some (withNext r id) := Heap.get_set _ _ _
  have next : mid.objects id = some (builtFunction r op r.functionProto 0 (lit "next") (lit "next")) :=
    (Heap.get_other _ _ _ _ distinct.symm).trans (Heap.get_set _ _ _)
  let final := mid.set p (kind.tagged r id)
  have codeAt : final.objects id = some (builtFunction r op r.functionProto 0 (lit "next") (lit "next")) :=
    (Heap.get_other _ _ _ _ distinct.symm).trans next
  refine ⟨final,?_,mid.get_set _ _,codeAt,⟨_,codeAt,rfl,rfl,rfl⟩⟩
  apply Runs.bind_normal first
  exact add_data r mid p (withNext r id) (.sym r.tagSymbol) (.string kind.tag) false true
    seen ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩ rfl

end Family
end Ecma262.Runtime.ContainerIterators
