module

public import Ecma262.Runtime.FunctionInvoke.Public
public import Ecma262.Runtime.ProxyAudit.Routing
public import Ecma262.Runtime.ReflectAuditOrdinary

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionInvoke
open ReferenceRecords
open RegExpReplaceAudit (decimalKey run_decimal readKey readLength run_length length_bound)
open OperatorsAudit (followed_assoc)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

variable {δ : Dispatch} {r initial : Realm} {h mid base final : Heap}
  {fn o obj proto target : ObjectId} {args xs : List Value}
  {v x y recv value array ctor : Value} {n i : Nat}
  {c : Cell} {e reason : Abrupt}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

open FunctionPrototype (Link Installed Op publicCall observed installed)
open WeakConstructors (enter)
open CollectionAbrupt (Published)

/- Pinned 14194 and 14205–14207 make the built-in context current
until evaluation of its body is complete. Releasing its resources
(26349–26353) does not itself remove this logical context. Proxy
[[Call]] may reach CreateArrayFromList (16293) before entering any
new callee. ArrayCreate (6245, 14438) therefore uses the intrinsic
of the still-current built-in realm (3104, 12009). -/
namespace RealmCase
open WeakConstructors (Entry)
open ProxyAudit (Active current)
variable {a p t u g : ObjectId} {rr : Realm}

/-- A callable, extensible bound target with no own properties. -/
def blank (g : ObjectId) : Cell :=
  {base := Ordinary.create none,flavor := .bound g .undefined [],callable := true}

def changed (g : ObjectId) (k : Key) (v : Value) : Cell :=
  {blank g with base := (Ordinary.create none).put k ⟨.data v true,true,true⟩}

def emptyArray (r : Realm) : Cell :=
  {base := arrayBase (some r.arrayProto) 0,flavor := .array}

def hooks (g : ObjectId) : Cell :=
  {base := (Ordinary.create none).put (key "apply") ⟨.data (.object g) true,true,true⟩}

private theorem write (found : h.objects t = some (blank g)) (k : Key) (v : Value) :
    Runs dispatch h (invoke t (.set k v (.object t))) (h.set t (changed g k v)) (.ok true) := by
  refine .step (response := .ok true) (h' := h.set t (changed g k v))
    (.invoke found (body := ordinarySet t k v (.object t)) rfl ?_) .done
  refine .step (.invoke found (body := .done none) rfl .done)
    (.step (.invoke found (body := .done none) rfl .done)
      (.step (.invoke found (body := .done none) rfl .done) ?_))
  exact .step (.invoke found (body := saveChange t (blank g) (true,(changed g k v).base))
    rfl (.step (.write found) .done)) .done

theorem writes (entry : Entry rr h g (.reflect .set) (lit "set") 3 false)
    (found : h.objects t = some (blank g)) (k : Key) (v recv : Value) :
    Runs dispatch h (call (.object g) recv [.object t,keyValue k,v])
      (h.set t (changed g k v)) (.ok (.boolean true)) := by
  apply entry.call_iff.mpr
  apply withContext_restores _ _ ((enter h rr g).set t (changed g k v)) _ _ _
  apply Runs.expose_normal
  change Runs _ _ (Reflect.set rr (.object t) (keyValue k) v none) _ _
  apply Runs.bind_normal (ReflectAudit.simple_key k rr)
  apply Runs.bind_normal (write (h := enter h rr g) found k v)
  exact .done

theorem trap (entry : Entry rr h g (.reflect .set) (lit "set") 3 false)
    (found : h.objects t = some (blank g)) (fresh : h.objects a = none) (k : Key) :
    let expanded := h.set a (emptyArray r)
    Runs dispatch h (Proxy.applyTrap (keyValue k) [] ⟨r,t,u,g⟩)
      (expanded.set t (changed g k (.object a))) (.ok (.boolean true)) := by
  intro expanded
  have ne : a ≠ t := by intro h; subst a; rw [found] at fresh; contradiction
  have retained : expanded.objects t = some (blank g) :=
    (Heap.get_other h a t _ ne.symm).trans found
  have moved : Entry rr expanded g (.reflect .set) (lit "set") 3 false := by
    obtain ⟨c,live,rest⟩ := entry.live
    have diff : a ≠ g := by intro h; subst a; rw [live] at fresh; contradiction
    exact ⟨_,(Heap.get_other h a g _ diff.symm).trans live,rest⟩
  have array : Runs dispatch h (createArrayFromList r []) expanded (.ok a) :=
    .step (.alloc fresh) .done
  exact Runs.bind_normal array (writes moved retained k (.object a) (.object u))

theorem invokes (entry : Entry rr h g (.reflect .set) (lit "set") 3 false)
    (found : h.objects t = some (blank g)) (handler : h.objects u = some (hooks g))
    (active : Active h p t u) (fresh : h.objects a = none) (k : Key) :
    let expanded := h.set a (emptyArray (current h initial))
    method dispatch p (.call (keyValue k) []) h
      (expanded.set t (changed g k (.object a))) (.ok (.boolean true)) := by
  intro expanded
  rw [← run_invoke]
  have row : ProxyAudit.table (.call (keyValue k) []) =
      some (key "apply",Proxy.applyTrap (keyValue k) []) := rfl
  apply (active.traps row).mpr
  have data : (hooks g).base.own (key "apply") =
      some ⟨.data (.object g) true,true,true⟩ := by simp [hooks,Ordinary.put]
  have get := ProxyAudit.exact_data (initial := initial) (opts := opts) (host := host)
    (policy := policy) handler ⟨rfl,fun _ => rfl⟩ data (.object u)
  refine .inr (.inl ⟨h,g,?_,trap entry found fresh k⟩)
  obtain ⟨c,live,_,_,callable,_⟩ := entry.live
  change run dispatch _ _ _ _
  rw [ComparisonAudit.run_handler]
  refine .inl ⟨h,.object g,?_,?_⟩
  · rw [← run_invoke]; exact get.run
  · rw [ComparisonAudit.handler,object_at live,callable,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩

/-- Reflect.set is the proxy's apply trap and stores the argument
array on the target at the property named by thisArg. Its prototype
comes from the realm of the installed call or apply built-in,
independently of both the caller and the trap function's own realm. -/
theorem observed_prototype (ins : Installed r h)
    (entry : Entry rr h g (.reflect .set) (lit "set") 3 false)
    (found : h.objects t = some (blank g)) (handler : h.objects u = some (hooks g))
    (active : Active h p t u) (enabled : h.objects p = some c) (ok : c.callable = true)
    (fresh : h.objects a = none) (k : Key) :
    ∃ f cell arr, Runs dispatch h (publicCall r .call (.object p) [keyValue k]) f (.ok (.boolean true)) ∧
      Runs dispatch h (publicCall r .apply (.object p) [keyValue k]) f (.ok (.boolean true)) ∧
      f.objects t = some cell ∧ cell.base.own k = some ⟨.data (.object a) true,true,true⟩ ∧
      f.objects a = some arr ∧ arr.flavor = .array ∧
      arr.base.prototype = some r.arrayProto := by
  let arr := emptyArray r
  let last := (h.set a arr).set t (changed g k (.object a))
  have diff : a ≠ t := by intro h; subst a; rw [found] at fresh; contradiction
  have forward (fn : ObjectId) : publish r h.contexts (method dispatch p (.call (keyValue k) []))
      (enter h r fn) last (.ok (.boolean true)) := by
    let entered := enter h r fn
    have trapEntry : Entry rr entered g (.reflect .set) (lit "set") 3 false := ⟨entry.live⟩
    have live : Active entered p t u := ⟨active.live⟩
    exact ⟨(entered.set a arr).set t (changed g k (.object a)),
      invokes trapEntry found handler live fresh k,rfl⟩
  obtain ⟨fn,link⟩ := ins.methods .call
  obtain ⟨f,applyLink⟩ := ins.methods .apply
  refine ⟨last,changed g k (.object a),arr,?_,?_,Heap.get_set ..,
    by simp [changed,Ordinary.put],(Heap.get_other _ _ _ _ diff).trans (Heap.get_set ..),rfl,rfl⟩
  · rw [call_live ins link enabled ok]; exact forward fn
  · rw [apply_short (args := [keyValue k]) ins applyLink enabled ok (.inl rfl)]
    exact forward f

end RealmCase
end Ecma262.Runtime.FunctionInvoke
