module

public import Ecma262.Runtime.TypedCopy.Public

@[expose] public section

namespace Ecma262.Runtime.TypedCopy
open StandardObjects TypedConstructors WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r : Realm} {h f : Heap} {o : ObjectId}

def Preserved (h f : Heap) := ∀ i, h.objects i ≠ none → f.objects i = h.objects i

theorem Preserved.prop (keep : Preserved h f) {k value} (atKey : own h o k = some value) :
    own f o k = some value := by
  unfold own at *
  rw [keep o (by intro no; rw [no] at atKey; contradiction)]
  exact atKey

theorem Preserved.entry (keep : Preserved h f) (link : Entry r h o op name arity ctor) :
    Entry r f o op name arity ctor := by
  obtain ⟨_,live,_⟩ := link.live
  exact link.after (keep _ (by simp [live]))

theorem Preserved.member (keep : Preserved h f) (link : Member r h o k name arity code) :
    Member r f o k name arity code := by
  obtain ⟨fn,atKey,proof⟩ := link
  exact ⟨fn,keep.prop atKey,keep.entry proof⟩

theorem Preserved.object (keep : Preserved h f)
    (installed : FundamentalConstructors.Installed r h .object) :
    FundamentalConstructors.Installed r f .object := by
  obtain ⟨c,live,owner,tag,callable,ctor,ext,name,parent,nm,len,proto,back,glob⟩ := installed.present
  exact ⟨c,(keep _ (by simp [live])).trans live,owner,tag,callable,ctor,ext,name,parent,nm,len,
    proto,keep.prop back,keep.prop glob⟩

theorem Preserved.typed (keep : Preserved h f)
    (installed : FundamentalConstructors.Installed r h .object)
    (array : Flatten.Installed r h) (ins : Abstract r h) : Abstract r f := by
  obtain ⟨_,_,_,_,props⟩ := installed.present
  have globalLive : h.objects r.globalObject ≠ none := by
    unfold FundamentalConstructors.Properties own at props
    intro empty
    simp [empty] at props
  obtain ⟨_,arr,_⟩ := array.array
  obtain ⟨c,found,rest⟩ := ins.ordinary
  have globalSame (k : Key) : own f r.globalObject k = own h r.globalObject k := by
    unfold own
    rw [keep _ globalLive]
  refine ⟨keep.entry ins.ctor,(globalSame _).trans ins.absent,?_,keep.prop ins.forward,
    keep.prop ins.backward,⟨c,(keep _ (by simp [found])).trans found,rest⟩,
    fun row yes => keep.member (ins.staticMethods row yes),keep.member ins.species,
    fun row yes => keep.member (ins.methods row yes),keep.member ins.sort,keep.member ins.sorted,
    keep.member ins.tag,?_,?_,?_⟩
  · intro k w en conf
    rw [globalSame]
    exact ins.hidden k w en conf
  · intro row yes
    obtain ⟨name,nm,getter⟩ := ins.getters row yes
    exact ⟨name,nm,keep.member getter⟩
  · unfold own
    rw [keep _ (by simp [found])]
    exact ins.iterator
  · unfold own
    rw [keep _ (by simp [found]),keep _ (by simp [arr])]
    exact ins.string

end Ecma262.Runtime.TypedCopy
