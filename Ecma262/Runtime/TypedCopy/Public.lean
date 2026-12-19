module

public import Ecma262.Runtime.TypedCopy.Bound

@[expose] public section

namespace Ecma262.Runtime.TypedCopy.Overlap
open ReferenceRecords TypedMoves TypedIndex Memory
open TypedConstructors (instanceCell localBuffer currentRealm)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2200

variable {r base : Realm} {h f : Heap} {src dest buf ctor : ObjectId}
    {x : Fin 256} {xs : Bytes} {n : Nat}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch base opts host policy

structure Setup (r : Realm) (h : Heap) (src dest buf ctor : ObjectId) (x : Fin 256) (xs : Bytes) : Prop where
  installed : FundamentalConstructors.Installed r h .object
  maker : h.objects ctor = some (bound r dest ctor)
  found : h.objects src = some (source r buf ctor xs.length)
  output : h.objects dest = some (target r buf xs.length)
  data : h.objects buf = some (localBuffer r .u8 (xs.length+1) (x::xs))
  limit : xs.length + 1 < 2^53

theorem begin_zero : ArrayMoves.clamped δ r .undefined n = success 0 := by
  unfold ArrayMoves.clamped
  have conv : OperatorsAudit.coercion δ (toIntegerOrInfinity r.options .undefined) =
      success (.finite 0) := rfl
  rw [conv,followed_success]
  simp [ArrayMoves.clamp]

def finalBuffer (r : Realm) (x : Fin 256) (n : Nat) :=
  localBuffer r .u8 (n+1) (List.replicate (n+1) x)

theorem effect (setup : Setup r h src dest buf ctor x xs) :
    ∃ final, slice dispatch r (.object src) .undefined .undefined h final (.ok (.object dest)) ∧
      final.objects buf = some (finalBuffer r x xs.length) ∧
      ∀ other, other ≠ buf → final.objects other = h.objects other := by
  obtain ⟨ins,maker,found,output,data,small⟩ := setup
  have live : validate dispatch (.object src) h h (.ok (actual src buf 0 xs.length)) :=
    good found rfl data (by decide)
  have result := create (base := base) (opts := opts) (host := host) (policy := policy)
    ins maker found output data (by omega)
  by_cases pos : xs.length > 0
  · obtain ⟨z,steps,done,rest⟩ := propagate (δ := dispatch) (i := 0) (x := x) (tail := xs) data
    refine ⟨z,.inl ⟨_,_,live,?_⟩,by simpa only [Nat.zero_add,finalBuffer] using done,rest⟩
    simp only [begin_zero,ArrayMoves.finishAt,ite_true,followed_success]
    change followed (species dispatch r src [.number (.ofInt xs.length)]) _ h z _
    refine .inl ⟨_,_,result,?_⟩
    simp only [show (actual src buf 0 xs.length).length = xs.length by rfl,Nat.sub_zero,pos,ite_true]
    refine .inl ⟨_,_,live,.inl ⟨_,fixedTypedArray buf .u8 1 xs.length,
      slots_ok.mpr ⟨rfl,_,output,rfl⟩,.inl ⟨_,(),?_,rfl,rfl⟩⟩⟩
    simp only [transfer,actual,fixedTypedArray,beq_self_eq_true,ite_true,TypedWitness.length,
      Nat.min_self,Nat.sub_zero,Buffer.Element.size,Nat.mul_one,typedPosition,Nat.zero_add]
    apply walk_ok.mpr
    simpa only [Nat.add_sub_cancel] using steps
  · cases xs with
    | cons => simp at pos
    | nil =>
      refine ⟨h,.inl ⟨_,_,live,?_⟩,data,fun _ _ => rfl⟩
      simp only [begin_zero,ArrayMoves.finishAt,ite_true,followed_success]
      exact .inl ⟨_,_,result,rfl,rfl⟩

theorem public_slice (ins : TypedConstructors.Abstract r h)
    (setup : Setup r h src dest buf ctor x xs) :
    ∃ final, Runs dispatch h (TypedPublic.publicCall r (lit "slice") (.object src) [])
      final (.ok (.object dest)) ∧ final.contexts = h.contexts ∧
      final.objects buf = some (finalBuffer r x xs.length) ∧
      ∀ other, other ≠ buf → final.objects other = h.objects other := by
  obtain ⟨fn,_,law⟩ := installed_slice (base := base) (opts := opts) (host := host)
    (policy := policy) (recv := .object src) (args := []) ins
  have fresh : Setup r (WeakConstructors.enter h r fn) src dest buf ctor x xs := by
    obtain ⟨standard,maker,found,output,data,limit⟩ := setup
    obtain ⟨c,seen,realm,flavor,props⟩ := standard.present
    exact ⟨⟨c,seen,realm,flavor,props⟩,maker,found,output,data,limit⟩
  obtain ⟨z,go,bytes,other⟩ := effect (base := base) (opts := opts) (host := host)
    (policy := policy) fresh
  exact ⟨{z with contexts := h.contexts},(law _ _).mpr ⟨_,go,rfl⟩,rfl,bytes,other⟩

end Ecma262.Runtime.TypedCopy.Overlap
