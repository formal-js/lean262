module

public import Ecma262.Runtime.StandardConstructors.Results

@[expose] public section

/-!
The Number, BigInt, Date, String and Array constructors.

The identity statements concern the initialization snapshots. Invocation
theorems take the current heap, so that prototype selection for a supplied
NewTarget and the effects of conversions need not occur on a pristine heap.
-/

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

def Instance (k : Kind) (args : List Value) (proto : ObjectId) (c : Cell) : Prop :=
  match k with
  | .number => ∃ n, c = Instances.wrapper proto (.number n)
  | .bigint => False
  | .date => ∃ n, c = Instances.dateCell proto n
  | .string => ∃ s, c = StringInstances.initial s (some proto) ∧ StringInstances.Shape s c
  | .array => ∃ n items, Array.layout args = some (n,items) ∧ Array.Contents proto n items c

theorem Instance.parent (ok : Instance k args proto c) : c.base.prototype = some proto := by
  cases k with
  | number | date => obtain ⟨_,rfl⟩ := ok; rfl
  | bigint => exact False.elim ok
  | string => obtain ⟨_,rfl,_⟩ := ok; rfl
  | array => obtain ⟨_,_,_,p⟩ := ok; exact p.parent

/-- Every successful construction, direct or via a derived constructor,
creates the corresponding instance. The chosen prototype comes from
the actual lookup on NewTarget and freshness is measured in the heap
*after* that lookup. Input conversion may have run arbitrary user code. -/
theorem Installed.constructed (live : Installed r h k)
    (run : Runs (ecmaDispatch caller opts host policy) h
      (construct (k.ctor r) args (some nt)) final (.ok o)) :
    ∃ first next proto cell,
      Runs (ecmaDispatch caller opts host policy) first
        (getPrototypeFromConstructor r nt (fun owner => k.prototype owner)) next (.ok proto) ∧
      next.objects o = none ∧ final.objects o = some cell ∧ Instance k args proto cell ∧
      cell.base.prototype = some proto := by
  cases k with
  | number =>
    obtain ⟨first,n,next,p,_,parent,free,rfl⟩ := live.number_iff.mp run
    exact ⟨first,next,p,_,parent,free,Heap.get_set ..,⟨n,rfl⟩,rfl⟩
  | date =>
    obtain ⟨first,n,next,p,_,parent,free,rfl⟩ := live.date_iff.mp run
    exact ⟨first,next,p,_,parent,free,Heap.get_set ..,⟨n,rfl⟩,rfl⟩
  | string =>
    obtain ⟨first,s,next,p,_,parent,free,rfl⟩ := live.string_iff.mp run
    exact ⟨first,next,p,_,parent,free,Heap.get_set ..,⟨s,rfl,StringInstances.shape_initial ..⟩,rfl⟩
  | bigint =>
    obtain ⟨_,_,_,bad⟩ := (live.bigint_iff args nt).mp run
    contradiction
  | array =>
    obtain ⟨next,p,n,items,cell,parent,free,ok,found,full⟩ := live.array_result run
    exact ⟨_,next,p,cell,parent,free,found,⟨n,items,ok,full⟩,full.parent⟩

theorem selected (target : Runs δ h (get nt (key "prototype")) mid (.ok (.object proto)))
    (r : Realm) (fallback : Realm → ObjectId) :
    Runs δ h (getPrototypeFromConstructor r nt fallback) mid (.ok proto) :=
  Runs.bind_normal target .done

theorem fallback (target : Runs δ h (get nt (key "prototype")) mid (.ok v))
    (primitive : v.kind ≠ .object)
    (realm : Runs δ mid (getFunctionRealm r nt) final (.ok owner)) (k : Kind) :
    Runs δ h (getPrototypeFromConstructor r nt (fun base => k.prototype base))
      final (.ok (k.prototype owner)) := by
  apply Runs.bind_normal target
  cases v <;> first | exact False.elim (primitive rfl) | apply Runs.bind_normal realm; exact .done

/-- The actual binding in the global heap, the two prototype edges
and the class heritage operation all refer to the same intrinsic object. -/
theorem initial {before globals : Heap} {thisValue : ObjectId} {config : StandardObjects.Options}
    (post : InitialState r before h globals thisValue config)
    (owner : RealmAudit.Index.AllOwned r globals) (ok : test r globals = true) (k : Kind) :
    Resolved r h globals k ∧ Installed r globals k ∧
    Runs (ecmaDispatch caller opts host policy) globals
      (ClassDefinition.superclassParents caller (.object (k.intrinsic.get r)))
      globals (.ok ⟨some (k.prototype r),k.intrinsic.get r⟩) := by
  have init := resolve post k
  have live := installed owner ok k
  rw [init.identity]
  exact ⟨init,live,live.parents caller⟩

end Ecma262.Runtime.StandardConstructors
