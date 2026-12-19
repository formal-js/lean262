module

public import Ecma262.Runtime.StableSort
public import Ecma262.Runtime.Installation.Optional

@[expose] public section

namespace Ecma262.Runtime.Installation
open Conformance RealmAudit.Index

variable {r : Realm} {h : Heap} {o : ObjectId} {name : JSString}
    {p : Option Property} {n : Nat} {op : ObjectProtoMethod}

def profile (r : Realm) (web : r.browser = true → r.options.web.enabled = true) : Profile :=
  {realm := r, host := {agentSignifier := r.agentSignifier}, sortPolicy := some StableSort.policy,
    htmlDDA := web}

theorem attr_ok (checked : attr h o name p = true) : hasOwn h o name p := by
  simpa [attr,Option.any_eq_true,hasOwn] using checked

theorem methodCode_inj (a b : ObjectProtoMethod) (eq : methodCode a = methodCode b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem function_ok (owned : AllOwned r h) (checked : function r h o op name n = true) :
    installedFunction r h o (.objectProto op) name n := by
  unfold function at checked
  rw [Option.any_eq_true] at checked
  obtain ⟨c,atO,ok⟩ := checked
  split at ok <;> try contradiction
  rename_i m flavor
  obtain ⟨code,callable,parent,named,len⟩ := of_decide_eq_true ok
  cases methodCode_inj m op code
  exact ⟨c,atO,flavor,owned o c atO callable,callable,parent,named,len⟩

theorem present (found : (h.objects o).bind (fun c => c.base.own (.str name)) = some desc) :
    hasOwn h o name (some desc) := by
  simpa [Option.bind_eq_some_iff,hasOwn] using found

theorem pair_ok (owned : AllOwned r h) (checked : pair r h = true) :
    if r.browser then protoPair r h else hasOwn h r.objectProto (lit "__proto__") none := by
  unfold pair at checked
  split
  · rename_i web
    rw [ite_eq_left web] at checked
    split at checked <;> try contradiction
    rename_i g s prop
    obtain ⟨getOk,setOk⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨g,s,present prop,function_ok owned getOk,function_ok owned setOk⟩
  · rename_i web
    rw [ite_eq_right web] at checked
    exact attr_ok checked

theorem legacy_ok (owned : AllOwned r h) (checked : legacy r h name n op = true) :
    if r.browser then installedMethod r h name n op else hasOwn h r.objectProto name none := by
  unfold legacy at checked
  split
  · rename_i web
    rw [ite_eq_left web] at checked
    split at checked <;> try contradiction
    rename_i fn prop
    exact ⟨fn,present prop,function_ok owned checked⟩
  · rename_i web
    rw [ite_eq_right web] at checked
    exact attr_ok checked

theorem optional (web : r.browser = true → r.options.web.enabled = true)
    (owned : AllOwned r h) (checked : test r h = true) :
    OptionalProperties (profile r web) h := by
  simp only [test,Bool.and_eq_true_iff,List.all_eq_true] at checked
  obtain ⟨⟨⟨shared,proto⟩,legacy⟩,weak⟩ := checked
  refine ⟨attr_ok shared,?_,?_,?_⟩
  · simpa [profile] using pair_ok owned proto
  · intro name n op mem
    simpa [profile] using legacy_ok owned (legacy (name,n,op) mem)
  · simpa [profile] using attr_ok weak

end Ecma262.Runtime.Installation
