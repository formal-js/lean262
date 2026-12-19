module

public import Ecma262.Runtime.TypedFolds.Prepare

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TypedFolds.Resize
open ArrayFolds (Operation miss select trial indices search_ok)
open ReferenceRecords
open TypedPublic (publicCall)
open DataBlocks (zeros)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {r caller : Realm} {opts : ScriptSyntax.Options} {h : Heap}
  {a b fn cb : ObjectId} {i j : Nat} {old : List Memory.Bytes}
local notation "dispatch" => ecmaDispatch caller opts

def twice (r : Realm) (h : Heap) (b : ObjectId) (old : List Memory.Bytes) :=
  after r (after r h b 2 old) b 0 (old ++ [zeros 2])

def answer : Operation → Value
  | .find _ ix => select ix miss
  | .reduce _ => .undefined

private theorem order (d : Bool) : ∃ i j, i < 2 ∧ j < 2 ∧ indices d 2 = [i,j] := by
  cases d
  · exact ⟨0,1,by decide,by decide,rfl⟩
  · exact ⟨1,0,by decide,by decide,rfl⟩

private theorem Scene.initial (s : Scene r h a b fn cb 2 old) (inside : i < 2) (recv : Value) :
    trial dispatch r a (.object cb) recv i h (after r h b 2 old) (.ok none) := by
  apply (trial_get (view := fixedTypedArray b .u8 0 2) s.source rfl rfl (by omega)).mpr
  exact followed_ok.mpr ⟨h,_,s.first inside,followed_ok.mpr ⟨_,_,s.fired _ _,rfl,rfl⟩⟩

private theorem Scene.later (s : Scene r h a b fn cb 0 old) (inside : i < 2) (recv : Value) :
    trial dispatch r a (.object cb) recv i h (after r h b 0 old) (.ok none) := by
  apply (lost_search (view := fixedTypedArray b .u8 0 2) s.source rfl rfl
    (by omega) (s.lost inside)).mpr
  exact followed_ok.mpr ⟨_,_,s.fired _ _,rfl,rfl⟩

theorem Scene.both (s : Scene r h a b fn cb 2 old) (op : Operation) (arg : Value) :
    effect dispatch r op (.object a) [.object cb,arg] h (twice r h b old) (.ok (answer op)) := by
  refine success_iff.mpr ⟨_,_,cb,_,s.validate,rfl,s.bound,rfl,?_⟩
  cases op with
  | find d ix =>
    obtain ⟨i,j,left,right,eq⟩ := order d
    change followed (searchAt dispatch r a 2 d (.object cb) arg)
      (fun recd => success (select ix recd)) _ _ _
    rw [searchAt,ite_eq_left (by decide),eq]
    exact followed_ok.mpr ⟨_,miss,search_ok.mpr (.inl
      ⟨.cons (s.initial left arg) (.cons (s.next.later right arg) .nil),rfl⟩),rfl,rfl⟩
  | reduce d =>
    obtain ⟨i,j,left,right,eq⟩ := order d
    change fold dispatch a (.object cb) (indices d 2) arg _ _ _
    rw [eq]
    exact fold_ok.mpr (.cons (s.first left) (s.fired _ _)
      (.cons ((lost_element (s.next.lost right)).mpr ⟨rfl,rfl⟩) (s.next.fired _ _) .nil))

theorem Scene.once (s : Scene r h a b fn cb 2 old) (d : Bool) :
    effect dispatch r (.reduce d) (.object a) [.object cb] h
      (after r h b 2 old) (.ok .undefined) := by
  refine success_iff.mpr ⟨_,_,cb,_,s.validate,rfl,s.bound,rfl,?_⟩
  obtain ⟨i,j,left,right,eq⟩ := order d
  change reduction dispatch a (.object cb) (indices d 2) none _ _ _
  rw [eq,reduction,followed_ok]
  exact ⟨_,_,s.first left,fold_ok.mpr (.cons (s.first right) (s.fired _ _) .nil)⟩

/-- After the first call invalidates the length-two view, each direction
still reaches its second callback, observing undefined. The complete
heap includes the second resize, even when the seed is undefined. -/
theorem public_twice (ins : TypedConstructors.Abstract r h) (s : Scene r h a b fn cb 2 old)
    (op : Operation) (arg : Value) :
    Runs dispatch h (publicCall r op.label (.object a) [.object cb,arg])
      (twice r h b old) (.ok (answer op)) := by
  obtain ⟨f,_,link⟩ := installed (caller := caller) (opts := opts) (host := {}) (policy := none)
    ins op (.object a) [.object cb,arg]
  exact (link _ _).mpr ⟨_,(s.entered f).both op arg,rfl⟩

/-- Without a seed the first value initializes the accumulator.
Only the second element triggers a resize. -/
theorem public_once (ins : TypedConstructors.Abstract r h) (s : Scene r h a b fn cb 2 old)
    (d : Bool) :
    Runs dispatch h (publicCall r (Operation.reduce d).label (.object a) [.object cb])
      (after r h b 2 old) (.ok .undefined) := by
  obtain ⟨f,_,link⟩ := installed (caller := caller) (opts := opts) (host := {}) (policy := none)
    ins (.reduce d) (.object a) [.object cb]
  exact (link _ _).mpr ⟨_,(s.entered f).once d,rfl⟩

end Ecma262.Runtime.TypedFolds.Resize
