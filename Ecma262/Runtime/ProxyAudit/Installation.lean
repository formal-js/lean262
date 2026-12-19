module

public import Ecma262.Runtime.CollectionConstructors.Execution
public import Ecma262.Runtime.WeakConstructors.Dispatch

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open StandardObjects WeakConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem intrinsic (r : Realm) :
    Intrinsic.Proxy.binding r = (lit "Proxy",r.proxyConstructor) ∧
    Intrinsic.Proxy.globalName = some (lit "Proxy") := ⟨rfl,rfl⟩

structure Installed (r : Realm) (h : Heap) : Prop where
  ctor : Entry r h r.proxyConstructor .proxyCtor (lit "Proxy") 2 true
  global : own h r.globalObject (key "Proxy") =
    some (Attributes.data {} (.object r.proxyConstructor))
  absent : own h r.proxyConstructor (key "prototype") = none
  revocable : ∃ f, own h r.proxyConstructor (key "revocable") =
    some (Attributes.data {} (.object f)) ∧ Entry r h f .proxyRevocable (lit "revocable") 2 false

private def label (ctor : Bool) := if ctor then lit "Proxy" else lit "revocable"
private def code (ctor : Bool) : Builtin := if ctor then .proxyCtor else .proxyRevocable

private def tagged (ctor : Bool) : Flavor → Bool
  | .builtin .proxyCtor => ctor
  | .builtin .proxyRevocable => !ctor
  | _ => false

private def entry (r : Realm) (h : Heap) (f : ObjectId) (ctor : Bool) :=
  (h.objects f).any fun c => tagged ctor c.flavor && decide (c.callable = true ∧
    c.constructor = ctor ∧ c.base.prototype = some r.functionProto ∧
    c.base.own (key "name") = some (metadata (.string (label ctor))) ∧
    c.base.own lengthKey = some (metadata (.number (.ofInt 2))))

def verify (r : Realm) (h : Heap) :=
  entry r h r.proxyConstructor true &&
  decide (own h r.globalObject (key "Proxy") = some (Attributes.data {} (.object r.proxyConstructor)) ∧
    own h r.proxyConstructor (key "prototype") = none) &&
  match own h r.proxyConstructor (key "revocable") with
  | some ⟨.data (.object f) true,false,true⟩ => entry r h f false
  | _ => false

variable {r initial : Realm} {h final : Heap} {o : ObjectId} {ctor : Bool}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {nt : Option ObjectId}

private theorem entry_sound (owners : RealmAudit.Index.AllOwned r h)
    (ok : entry r h o ctor = true) : Entry r h o (code ctor) (label ctor) 2 ctor := by
  simp only [entry,Option.any_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨c,found,tag,callable,rest⟩ := ok
  refine ⟨c,found,owners _ _ found callable,?_,callable,rest⟩
  unfold tagged at tag
  split at tag <;> cases ctor <;> first | assumption | contradiction

theorem sound (owners : RealmAudit.Index.AllOwned r h) (ok : verify r h = true) :
    Installed r h := by
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨ctor,global,absent⟩,fn⟩ := ok
  refine ⟨entry_sound owners ctor,global,absent,?_⟩
  split at fn <;> try contradiction
  exact ⟨_,by assumption,entry_sound owners fn⟩

theorem Installed.live (installed : Installed r h) :
    CollectionConstructors.Live .proxy r h := by
  obtain ⟨c,found,realm,tag,callable,enabled,proto,_⟩ := installed.ctor.live
  have absent := installed.absent
  simp only [own,found,Option.bind_some] at absent
  exact ⟨c,found,realm,tag,callable,enabled,proto,installed.global,absent⟩

end Ecma262.Runtime.ProxyAudit
