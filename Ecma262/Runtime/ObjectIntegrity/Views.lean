module

public import Ecma262.Runtime.ObjectIntegrity.Methods
public import Ecma262.Runtime.TypedIndex.Fixed
public import Ecma262.Runtime.TypedConstructorsStore

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectIntegrity.Views
open ReferenceRecords TypedConstructors Buffer
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2500

variable {δ : Dispatch} {r initial : Realm} {o b : ObjectId} {h : Heap}
  {n : Nat} {e : Element} {xs : Memory.Bytes}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

def closed (r : Realm) (e : Element) (b : ObjectId) (n : Nat) : Cell :=
  {instanceCell (r.typedProto e) (fixedTypedArray b e 0 n) with
    base := (Ordinary.create (some (r.typedProto e))).preventExtensions}

def after (h : Heap) (o b : ObjectId) (r : Realm) (e : Element) (n : Nat) :=
  replace h o (closed r e b n)

private theorem prevent (data : Local h r e o b n xs) :
    method dispatch o .prevent h (after h o b r e n) (.ok true) := by
  refine ⟨_,typedPrevent o (instanceCell (r.typedProto e) (fixedTypedArray b e 0 n)),data.view,rfl,?_⟩
  have fixed : Runs dispatch h (isTypedArrayFixedLength o) h (.ok true) := by
    refine .step (.read data.view) ?_
    simp only [Program.bind,instanceCell,fixedTypedArray]
    refine .step (.read data.backing) ?_
    simp only [Program.bind,localBuffer,BufferConstructors.filled]
    exact .step .resolve .done
  unfold typedPrevent
  apply Runs.bind_normal fixed
  simp only [ite_true]
  apply (ArrayInstances.save_iff data.view _).mpr
  simp only [ite_true,store_base data.view _ (prevent_unchanged _)]
  exact ⟨rfl,trivial⟩

private theorem witness (data : Local h r e o b n xs) :
    let m := after h o b r e n
    Runs δ m (makeTypedArrayWithBufferWitnessRecord o .sc)
      m (.ok ⟨o,fixedTypedArray b e 0 n,some (e.size*n)⟩) := by
  intro m
  have backing : m.objects b = some (localBuffer r e n xs) := by
    simp only [m,after,replace,data.distinct.symm,ite_false,data.backing]
  change run δ _ _ _ _
  rw [TypedIndex.run_witness]
  exact (TypedIndex.fixed_witness (replace_at h o (closed r e b n))
    (view := fixedTypedArray b e 0 n) rfl backing
    (b := {data := some (.localBytes xs),byteLength := e.size*n}) rfl rfl).mpr ⟨rfl,rfl⟩

private def step (i : Nat) (ks : List Key) : Program (ForInStep (List Key)) := do
  return .yield ((← indexKey i)::ks)

private theorem names (start count : Nat) (prev : List Key) :
    ∃ later : List Key, Runs δ h (forIn (List.range' start count) prev step) h
      (.ok (later.reverse ++ prev)) := by
  induction count generalizing start prev with
  | zero => exact ⟨[],.done⟩
  | succ n ih =>
    obtain ⟨s,fmt⟩ := Number.ToString.total (Number.ofInt start) decimal
    have name : Runs δ h (indexKey start) h (.ok (.str s)) := by
      change run δ _ _ _ _
      rw [ArrayMoves.run_index]
      exact ⟨rfl,s,fmt,rfl⟩
    obtain ⟨later,tail⟩ := ih (start+1) (.str s :: prev)
    refine ⟨.str s :: later,?_⟩
    simp only [List.range'_succ,List.forIn_cons,Bind.bind,step,Program.bind_assoc,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact Runs.bind_normal name tail

private theorem keys (data : Local h r e o b n xs) (positive : 0 < n) :
    let m := after h o b r e n
    ∃ k later, method dispatch o .ownKeys m m (.ok (k::later)) ∧
      Runs dispatch m (typedArrayKey (currentRealm m initial) k) m (.ok (some (.ofInt 0))) := by
  intro m
  obtain ⟨s,fmt⟩ := Number.ToString.total (Number.ofInt 0) decimal
  have name : Runs dispatch m (indexKey 0) m (.ok (.str s)) := by
    change run dispatch _ _ _ _
    rw [ArrayMoves.run_index]
    exact ⟨rfl,s,fmt,rfl⟩
  let choice : NumericText.Choice := fun _ _ => false
  have key : Index.IntegerIndex choice (.str s) 0 :=
    (Index.integer_iff _ _ _).mpr ⟨⟨s,rfl,Index.ofInt_digits 0 (by decide) fmt⟩,by decide⟩
  obtain ⟨later,run⟩ := names (δ := dispatch) (h := m) 1 (n-1) [.str s]
  refine ⟨.str s,later,?_,(index key (currentRealm m initial) dispatch m).1⟩
  refine ⟨closed r e b n,typedOwnKeys (currentRealm m initial) o (closed r e b n),
    replace_at h o _,rfl,?_⟩
  have inside :
      (TypedWitness.mk o (fixedTypedArray b e 0 n) (some (e.size*n))).outOfBounds = false := by
    simp [TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  unfold typedOwnKeys
  apply Runs.bind_normal (witness data)
  simp only [inside,Bool.false_eq_true,ite_false]
  simp only [TypedWitness.length,fixedTypedArray,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one,Bind.bind,closed,instanceCell,
    Ordinary.preventExtensions,Ordinary.create,List.forIn_nil]
  have generated : Runs dispatch m (forIn (List.range' 0 n) [] step)
      m (.ok (later.reverse ++ [Key.str s])) := by
    rw [show List.range' 0 n = 0 :: List.range' 1 (n-1) from by
      cases n <;> first | contradiction | rw [List.range'_succ]; rfl]
    simp only [List.forIn_cons,step,Bind.bind,Program.bind_assoc]
    exact Runs.bind_normal name run
  apply Runs.bind_normal generated
  change Runs dispatch m (.done ((later.reverse ++ [Key.str s]).reverse)) _ _
  rw [List.reverse_append,List.reverse_reverse]
  exact .done

private theorem valid (data : Local h r e o b n xs) (positive : 0 < n) :
    let m := after h o b r e n
    Runs δ m (isValidIntegerIndex o (.ofInt 0)) m (.ok true) := by
  intro m
  have backing : m.objects b = some (localBuffer r e n xs) := by
    simp only [m,after,replace,data.distinct.symm,ite_false,data.backing]
  have inside :
      (TypedWitness.mk o (fixedTypedArray b e 0 n) (some (e.size*n))).outOfBounds = false := by
    simp [TypedWitness.outOfBounds,fixedTypedArray,Nat.mul_comm n]
  change run δ _ _ _ _
  rw [TypedIndex.run_valid]
  apply (TypedIndex.fixed_valid (replace_at h o (closed r e b n))
    (view := fixedTypedArray b e 0 n) rfl backing
    (b := {data := some (.localBytes xs),byteLength := e.size*n}) rfl rfl).mpr
  refine ⟨rfl,?_⟩
  change Except.ok true = Except.ok
    (!(TypedWitness.mk o (fixedTypedArray b e 0 n) (some (e.size*n))).outOfBounds && decide (0 < n))
  rw [inside,decide_eq_true positive]
  rfl

private theorem own (data : Local h r e o b n xs) (positive : 0 < n) {k : Key}
    (parse : Runs dispatch (after h o b r e n) (typedArrayKey
      (currentRealm (after h o b r e n) initial) k) (after h o b r e n) (.ok (some (.ofInt 0)))) :
    let m := after h o b r e n
    ∃ v, method dispatch o (.own k) m m (.ok (some ⟨.data v true,true,true⟩)) := by
  intro m
  have count : (xs.take e.size).length = e.size := by
    have fit := data.fits positive
    simp only [Nat.zero_mul,Nat.zero_add] at fit
    rw [List.length_take,Nat.min_eq_left fit]
  let num := rawBytesToNumeric e (xs.take e.size) host.agent.littleEndian count
  have read : Runs dispatch m (typedArrayGetElement o (.ofInt 0)) m (.ok (typedValue num)) := by
    unfold typedArrayGetElement
    apply Runs.bind_normal (valid data positive)
    refine .step (.read (replace_at h o (closed r e b n))) ?_
    simp only [Program.bind,closed,instanceCell]
    have backing : m.objects b = some (localBuffer r e n xs) := by
      simp only [m,after,replace,data.distinct.symm,ite_false,data.backing]
    refine .step (.read backing) ?_
    simp only [Program.bind,localBuffer,BufferConstructors.filled]
    refine .step .resolve (.step .resolve (.step .agent ?_))
    change Runs dispatch m ((decodeElement e
      ((xs.drop (0*e.size)).take e.size) host.agent.littleEndian).bind
      (fun a => .done (typedValue a))) _ _
    rw [Nat.zero_mul,List.drop_zero,decodeElement,dite_eq_left count]
    exact .done
  refine ⟨typedValue num,_,typedOwn (currentRealm m initial) o (closed r e b n) k,
    replace_at h o _,rfl,?_⟩
  unfold typedOwn
  apply Runs.bind_normal parse
  apply Runs.bind_normal read
  cases num <;> exact .done

/-- An actual partial failure for every non-empty fresh-shape local
typed view. PreventExtensions commits. The first integer key rejects
Configurable false, leaving the object closed despite the TypeError. -/
theorem fails (data : Local h r e o b n xs) (positive : 0 < n) (level : Level) :
    Runs dispatch h (ObjectFn.restrict level (.object o))
      (after h o b r e n) (.error (.fault .typeError)) := by
  let m := after h o b r e n
  obtain ⟨k,later,names,parse⟩ := keys (initial := initial) (host := host) (opts := opts)
    (policy := policy) data positive
  have refuse : ∀ desc : Descriptor, desc.configurable = some false →
      method dispatch o (.defineOwn k desc) m m (.ok false) := by
    intro desc cfg
    refine ⟨_,typedDefine (currentRealm m initial) o (closed r e b n) k desc,replace_at h o _,rfl,?_⟩
    unfold typedDefine
    apply Runs.bind_normal parse
    apply Runs.bind_normal (valid data positive)
    simp only [typedPropertyAllowed,cfg,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false]
    exact .done
  apply restrict_error.mpr
  refine .inl (.inr ⟨m,prevent data,.inr ⟨m,_,names,[],k,later,m,rfl,.nil,?_⟩⟩)
  cases level with
  | sealed => exact sealed_error.mpr (.inr ⟨refuse _ rfl,rfl⟩)
  | frozen =>
    obtain ⟨v,read⟩ := own data positive parse
    exact frozen_error.mpr (.inr ⟨_,_,read,.inr ⟨refuse _ rfl,rfl⟩⟩)

/-- The installed call materializes the exception in the method's
realm after closing the view and restores the original contexts. -/
theorem public_failure {realm : Realm} {id : ObjectId}
    (ins : ObjectPublic.Installed realm h) (data : Local h r e o b n xs)
    (positive : 0 < n) (level : Level) (fresh : h.objects id = none)
    (recv : Value) (tail : List Value) :
    Runs dispatch h (ObjectPublic.publicCall realm (Action.restrict level).op recv (.object o :: tail))
      ((after h o b r e n).set id (errorCell (realm.errorProto (.native .typeError))))
      (.error (.thrown (.object id))) := by
  obtain ⟨fn,_,pub⟩ := installed (initial := initial) (opts := opts) (host := host) (policy := policy)
    ins (.restrict level) recv (.object o::tail)
  let m := WeakConstructors.enter h realm fn
  have localData : Local m r e o b n xs := ⟨data.distinct,data.view,data.backing,data.count⟩
  have step : run dispatch ((Action.restrict level).program (.object o))
      m (after m o b r e n) (.error (.fault .typeError)) :=
    fails localData positive level
  rw [run_perform] at step
  have diff : id ≠ o := by rintro rfl; rw [data.view] at fresh; contradiction
  have unused : (after m o b r e n).objects id = none := by
    simp only [after,replace,diff,ite_false]
    exact fresh
  apply (pub _ _).mpr
  exact ⟨_,_,_,step,⟨id,unused,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.ObjectIntegrity.Views
