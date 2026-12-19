module

public import Ecma262.Runtime.PromiseHandlers.Order
public import Ecma262.Runtime.PromiseAudit.States.Delivery

@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open PromiseAudit PromiseAudit.States RealmStages ReferenceRecords HostLayer

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {fn o ctor a b : ObjectId} {recv v : Value} {args : List Value}
    {i j k : Nat} {s : PromiseState} {out : Outcome Value} {side : Bool}
local notation "dispatch" => ecmaDispatch caller opts

theorem inherit_then (live : Installed r h i) (cell : h.objects o = some (plain r s)) :
    Runs dispatch h (get o (key "then")) h (.ok (.object ⟨i+11⟩)) := by
  let keyThen := key "then"
  refine .step (.invoke cell (body := ordinaryGet o keyThen (.object o)) rfl ?_) .done
  refine .step (.invoke cell (body := .done none) rfl .done) ?_
  refine .step (.invoke cell (body := .done (some r.promiseProto)) rfl .done) ?_
  refine .step (.invoke live.proto (body := ordinaryGet r.promiseProto keyThen (.object o)) rfl ?_) .done
  exact .step (.invoke live.proto (body := .done ((inherited r i).base.own keyThen)) rfl .done) .done

theorem use_then (live : Installed r h i) (cell : h.objects o = some (plain r s))
    (go : Runs dispatch h (call (.object ⟨i+11⟩) (.object o) args) f out) :
    Runs dispatch h (invokeValue r (.object o) (key "then") args) f out := by
  change run _ _ _ _ _
  rw [ArrayJoin.run_invoked,ArrayJoin.invoked,objectFor,followed_success]
  exact .inl ⟨_,_,Conventions.method_iff.mp (inherit_then live cell),
    (show dispatchCall dispatch (.object ⟨i+11⟩) (.object o) args h f out by
      rw [←run_call,run]; exact go)⟩

def registered (r : Realm) (h : Heap) (o fn : ObjectId) (s : PromiseState) (i k j : Nat) :=
  let entry := entered r ⟨i+10⟩ h
  let made := both entry r r.promiseConstructor fn ⟨k⟩ ⟨k+1⟩
  let last := afterThen r made i (k+2) j s o ⟨k⟩ ⟨k+1⟩
  {last with contexts := h.contexts}

/-- From the installed public method through the ordinary promise's own
species lookup, the inherited then call, second species lookup, capability
creation, and registration of the two fresh closures. The host here has
the default callback hooks. No assumption that the promise is pending. -/
theorem standard (live : Installed r h i) (cell : h.objects o = some (plain r s))
    (ok : Has h Cell.callable fn) (clear : Clear ⟨h,k⟩) (free : vacant h j)
    (tail : List Value) :
    let final := registered r h o fn s i k j
    let cap := capAt (k+2)
    Runs dispatch h (publicCall r (lit "finally") (.object o) (.object fn :: tail))
      final (.ok (.object cap.promise)) ∧
    Handlers r final r.promiseConstructor fn ⟨k⟩ ⟨k+1⟩ ∧
    final.objects o = some (attached r s cap ⟨k⟩ ⟨k+1⟩) ∧
    Observed h final s (some cap) (some ⟨⟨k⟩,none⟩) (some ⟨⟨k+1⟩,none⟩) := by
  intro final cap
  let entry := entered r ⟨i+10⟩ h
  let made := both entry r r.promiseConstructor fn ⟨k⟩ ⟨k+1⟩
  let last := afterThen r made i (k+2) j s o ⟨k⟩ ⟨k+1⟩
  have here : Extends h entry := ⟨fun _ _ seen => seen,fun _ _ seen => seen⟩
  have start := here.installed live
  have space : Clear ⟨entry,k⟩ := clear
  have fa : entry.objects ⟨k⟩ = none := space _ (Nat.le_refl _)
  have fb : entry.objects ⟨k+1⟩ = none := space _ (Nat.le_succ _)
  obtain ⟨pair,keep⟩ := handlers (r := r) (fn := fn) (ctor := r.promiseConstructor)
    fa fb (by simp)
  have more : Clear ⟨made,k+2⟩ :=
    (space.advance r (.promiseClosure (.finallyDo r.promiseConstructor fn false)) 1 JSString.empty).advance
      r (.promiseClosure (.finallyDo r.promiseConstructor fn true)) 1 JSString.empty
  have madeLive : Installed r made i := keep.installed start
  have atO : made.objects o = some (plain r s) := keep.1 o _ cell
  obtain ⟨ran,saved,obs,preserved,_⟩ := standard_then (caller := caller) (opts := opts)
    madeLive atO pair.yes.code pair.no.code more free
  have can : Has entry Cell.callable fn := ok
  have inner : Runs dispatch entry (PromiseFn.finallyDo r (.object o) (.object fn))
      last (.ok (.object cap.promise)) :=
    order.mpr (.inl ⟨entry,_,States.choose start cell,(paired can).mpr
      ⟨_,_,fa,fb,pair.distinct,use_then madeLive atO ran⟩⟩)
  have code : Code r h ⟨i+10⟩ (.promiseMethod .finallyDo) := live.code (.tail _ (.head _))
  have getFinally : TemplateAudit.Exact dispatch h (get r.promiseProto (.str (lit "finally")))
      h (.object ⟨i+10⟩) :=
    ProxyAudit.exact_data (k := .str (lit "finally")) live.proto ⟨rfl,fun _ => rfl⟩
      (w := true) (e := false) (b := true) rfl _
  have away {q : ObjectId} (empty : entry.objects q = none) : q ≠ o := by
    rintro rfl
    have atQ : entry.objects q = some (plain r s) := cell
    rw [atQ] at empty
    contradiction
  refine ⟨?_,⟨pair.distinct,?_,?_⟩,saved,?_⟩
  · simp only [publicCall,Bind.bind]
    rw [ProxyAudit.exact_bind getFinally,code.call_iff]
    exact active_normal.mpr ⟨last,inner,rfl⟩
  · obtain ⟨_,found,rest⟩ := pair.yes.live
    exact ⟨_,preserved _ _ (away fa) found,rest⟩
  · obtain ⟨_,found,rest⟩ := pair.no.live
    exact ⟨_,preserved _ _ (away fb) found,rest⟩
  · exact ⟨obs.prefixKept,obs.fulfilled,obs.rejected,obs.pending,obs.settled⟩

end Ecma262.Runtime.PromiseHandlers
