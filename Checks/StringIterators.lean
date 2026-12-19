import Ecma262.Runtime.StringIterators

namespace Checks.StringIterators
open Ecma262 Runtime Runtime.StringIterators
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private def source (r : Realm) := StringInstances.initial JSString.empty (some r.objectProto)

/-- Use the standard realm's two distinct prototype addresses. The source
has its length descriptor and the iterator prototype is still unadorned. -/
private def before (r : Realm) : Heap where
  objects := fun o =>
    if o = r.stringProto then some (source r)
    else if o = r.stringIteratorProto then some (ContainerIterators.Family.base r)
    else none
  envs := fun _ => none

theorem from_layout (p : RealmLayout.Policies) (s : JSString) :
    let r := RealmLayout.realm p
    Session r (before r) (source r) 1000 s ((UTF16.stringToCodePoints s).map chunk) := by
  intro r
  have src : r.stringProto = ⟨123⟩ := rfl
  have it : r.stringIteratorProto = ⟨60⟩ := rfl
  have diff : r.stringIteratorProto ≠ r.stringProto := by rw [src,it];decide
  apply installed r (c := source r) (h := before r)
  · simp [before]
  · rfl
  · rfl
  · rfl
  · simp [source,StringInstances.initial,Ordinary.put,Ordinary.create,lengthKey]
  · simp [before,diff]
  · intro j late
    have first : ObjectId.mk j ≠ r.stringProto := by rw [src];intro eq;cases eq;omega
    have second : ObjectId.mk j ≠ r.stringIteratorProto := by rw [it];intro eq;cases eq;omega
    simp [before,first,second]
  · rfl

theorem empty_string (p : RealmLayout.Policies) :
    let r := RealmLayout.realm p
    Session r (before r) (source r) 1000 JSString.empty [] :=
  from_layout p JSString.empty

/-- Leading lone trail, ASCII, unmatched lead, surrogate pair, maximal
code point, and a final unpaired lead. Each result is observed by
the installed next method and survives in the final traversal heap. -/
def mixed : JSString :=
  ⟨[0xDC00,65,0xD800,0xD83D,0xDE00,0xDBFF,0xDFFF,0xD801],by decide⟩

def words : List JSString := [
  ⟨[0xDC00],by decide⟩, ⟨[65],by decide⟩, ⟨[0xD800],by decide⟩,
  ⟨[0xD83D,0xDE00],by decide⟩, ⟨[0xDBFF,0xDFFF],by decide⟩, ⟨[0xD801],by decide⟩]

theorem mixed_string (p : RealmLayout.Policies) :
    let r := RealmLayout.realm p
    Session r (before r) (source r) 1000 mixed words := by
  have eq : (UTF16.stringToCodePoints mixed).map chunk = words := by decide
  rw [← eq]
  exact from_layout p mixed

theorem contents (p : RealmLayout.Policies) :
    let r := RealmLayout.realm p
    ∃ first last, Walk (RealmStages.stageDispatch r) r r ⟨1001⟩ ⟨1003⟩ 1004 first words last ∧
      last.objects ⟨1007⟩ =
        some (Enumeration.hasDone r (.string ⟨[0xD83D,0xDE00],by decide⟩) false) ∧
      last.objects ⟨1010⟩ = some (Enumeration.hasDone r .undefined true) ∧
      last.generators ⟨1003⟩ = none := by
  intro r
  obtain ⟨_,initial,f,_,_,_,_,walk,done,_⟩ := mixed_string p
  exact ⟨initial,f,walk,walk.atIndex 3 (by decide),walk.atIndex 6 (by decide),done.released⟩

end Checks.StringIterators
