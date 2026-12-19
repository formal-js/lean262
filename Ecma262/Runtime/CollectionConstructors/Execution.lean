module

public import Ecma262.Runtime.CollectionConstructors.Live

@[expose] public section

namespace Ecma262.Runtime.CollectionConstructors
open CollectionInstances (context enter)

variable {r : Realm} {h : Heap} {t : Target} {initial : Realm}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv : Value} {nt : Option ObjectId} {o : ObjectId}

theorem Live.reject (ok : Live t r h) (fresh : h.objects o = none) :
    Runs (ecmaDispatch initial opts host policy) h (Runtime.call (.object (t.ctor r)) recv args)
      (h.set o (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object o))) := by
  obtain ⟨_,found,_,_,callable,_⟩ := ok.present
  refine .step (.read found) ?_
  simp only [Program.bind,callable,ite_true]
  apply ok.call.mpr
  let d := ecmaDispatch initial opts host policy
  let mid := enter h r (t.ctor r)
  have failed : Runs d mid (Program.raise .typeError : Program Value) mid
      (.error (.fault .typeError)) := .done
  exact withContext_restores d h _ (context r (t.ctor r)) _ _ (failed.expose_fault r fresh)

theorem Live.proxy {target handler : ObjectId} {c : Cell} (ok : Live .proxy r h)
    (found : h.objects target = some c) (fresh : h.objects o = none)
    (a : argument args 0 = .object target) (b : argument args 1 = .object handler) :
    Runs (ecmaDispatch initial opts host policy) h (Runtime.construct r.proxyConstructor args nt)
      (h.set o (proxyCell target handler c)) (.ok o) := by
  apply ok.construct.mpr
  let d := ecmaDispatch initial opts host policy
  let mid := enter h r r.proxyConstructor
  have made : Runs d mid (proxyCreate (argument args 0) (argument args 1))
      (mid.set o (proxyCell target handler c)) (.ok o) :=
    proxy_create.mpr ⟨_,_,_,a,b,found,fresh,rfl⟩
  exact withContext_restores d h _ (context r r.proxyConstructor) _ _ (made.expose_normal r)

theorem Live.empty {k : CollectionInstances.Kind} (ok : Live (.collection k) r h)
    (fresh : h.objects o = none) (absent : argument args 0 = .undefined ∨ argument args 0 = .null) :
    Runs (ecmaDispatch initial opts host policy) h (Runtime.construct (k.ctor r) args)
      (h.set o (k.cell (k.prototype r) [])) (.ok o) := by
  obtain ⟨c,found,owner,code,_,enabled,_,_,prop⟩ := ok.present
  apply CollectionInstances.intrinsic_new initial opts host policy found
    ⟨code,owner,enabled⟩ _ fresh absent
  change h.objects (k.ctor r) = some c at found
  exact ⟨false,false,false,by simp only [StandardObjects.own,found,Option.bind_some]; exact prop⟩

end Ecma262.Runtime.CollectionConstructors
