module

public import Ecma262.Runtime.ProxyAudit.Revocation
public import Ecma262.Runtime.Invariants

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open Invariants
open TemplateAudit (Exact)
open CollectionConstructors (proxyCell)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {r initial : Realm} {h final : Heap} {δ : Dispatch} {c obj fn : Cell}
    {f o t u p : ObjectId} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {args : List Value} {recv : Value}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Fresh.found (fresh : Fresh h p f o) (r : Realm) (t u : ObjectId) (c : Cell) :
    let a := result h r t u c p f o
    a.objects p = some (proxyCell t u c) ∧ a.objects f = some (revoker r p) ∧
    a.objects o = some (pair r p f) := by
  simp only [result,publish,Heap.get_other _ _ _ _ fresh.op.symm,Heap.get_other _ _ _ _ fresh.ofn.symm,
    Heap.get_other _ _ _ _ fresh.fp.symm,Heap.get_set,and_self]

theorem Fresh.frame (fresh : Fresh h p f o) (r : Realm) (t u : ObjectId)
    (c : Cell) {x : ObjectId} {old : Cell} (live : h.objects x = some old) :
    (result h r t u c p f o).objects x = some old := by
  have keep (y) (free : h.objects y = none) : x ≠ y := by rintro rfl; simp [live] at free
  simp only [result,publish,Heap.get_other _ _ _ _ (keep _ fresh.proxy),
    Heap.get_other _ _ _ _ (keep _ fresh.fn),Heap.get_other _ _ _ _ (keep _ fresh.obj),live]

theorem Fresh.active {a : Cell} (fresh : Fresh h p f o) (r : Realm)
    (target : h.objects t = some c) (handler : h.objects u = some a) :
    let g := result h r t u c p f o
    g.objects p = some (proxyCell t u c) ∧ activeProxy g (proxyCell t u c) :=
  ⟨(fresh.found r t u c).1,new_proxy _ _ _ _ _ (fresh.frame _ _ _ _ target)
    (fresh.frame _ _ _ _ handler)⟩

theorem metadata (r : Realm) (p f : ObjectId) :
    let fn := revoker r p
    let returned := pair r p f
    fn.initialName = some JSString.empty ∧ fn.realm = some r ∧ fn.base.prototype = some r.functionProto ∧
    fn.callable = true ∧ fn.constructor = false ∧
    fn.base.own lengthKey = some ⟨.data (.number .zero) false,false,true⟩ ∧
    fn.base.own (key "name") = some ⟨.data (.string JSString.empty) false,false,true⟩ ∧
    fn.base.own (key "prototype") = none ∧
    returned.base.prototype = some r.objectProto ∧
    returned.base.order = [key "proxy",key "revoke"] ∧
    returned.base.own (key "proxy") = some ⟨.data (.object p) true,true,true⟩ ∧
    returned.base.own (key "revoke") = some ⟨.data (.object f) true,true,true⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem read_pair (found : h.objects o = some (pair r p f)) :
    Exact dispatch h (get o (key "proxy")) h (.object p) ∧
    Exact dispatch h (get o (key "revoke")) h (.object f) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,one,two⟩ := metadata r p f
  exact ⟨exact_data found ⟨rfl,fun _ => rfl⟩ one _,exact_data found ⟨rfl,fun _ => rfl⟩ two _⟩

theorem proxy_table {slot : Option (ObjectId × ObjectId)}
    (live : h.objects p = some c) (tag : c.flavor = .proxy slot)
    (bare : c.typedArray = none) (ctor : c.constructor = true → c.callable = true) :
    MethodTable initial opts dispatch h p c (fun _ => False) := by
  refine ⟨live,ctor,?_⟩
  intro α m _
  have ready : ∃ body, (dispatch).body h.contexts p c m = some body := by
    simp only [ecmaDispatch,runtimeDispatch,tag,bare,Option.isSome_none,Bool.false_eq_true,
      ite_false,objectDispatch]
    cases m <;> exact ⟨_,rfl⟩
  obtain ⟨body,pick⟩ := ready
  refine ⟨_,pick,False.elim,?_⟩
  intro _
  simp only [prescribed,family,tag,implementation]
  exact ⟨_,pick,fun _ _ => Iff.rfl⟩

private theorem unchanged (live : final.objects o = some c) (revocable : ObjectId → Prop) :
    ∃ c', final.objects o = some c' ∧ family c' = family c ∧
      match c.flavor with
      | .immutablePrototype => immutablePrototypeTransition c c'
      | .proxy _ => proxyTransition (revocable o) c c'
      | .string s => c'.flavor = .string s
      | .bound f t args => c'.flavor = .bound f t args
      | _ => True := by
  refine ⟨_,live,rfl,?_⟩
  cases tag : c.flavor <;> try trivial
  · exact ⟨_,tag,rfl,rfl,.inl tag⟩

theorem transitions (keep : ∀ o c, h.objects o = some c → final.objects o = some c)
    (revocable : ObjectId → Prop) :
    ordinaryTransition h final ∧ exoticTransition revocable h final :=
  ⟨fun _ _ old _ => ⟨_,keep _ _ old,rfl,Preserves.refl _⟩,
    fun _ _ old _ => unchanged (keep _ _ old) revocable⟩

theorem Fresh.transitions (fresh : Fresh h p f o) (r : Realm) (t u : ObjectId)
    (c : Cell) (revocable : ObjectId → Prop) :
    let g := result h r t u c p f o
    ordinaryTransition h g ∧ exoticTransition revocable h g :=
  ProxyAudit.transitions (fun _ _ old => fresh.frame _ _ _ _ old) _

/-- The one-shot change satisfies the model's preservation obligations for
the whole heap, including every object unrelated to the proxy. -/
theorem clear_transitions (found : h.objects f = some fn) (tag : fn.flavor = .revoker (some p))
    (present : h.objects p = some obj) (active : obj.flavor = .proxy (some (t,u)))
    (ne : f ≠ p) (revocable : ObjectId → Prop) (allowed : revocable p) :
    let last := cleared h f p fn obj
    ordinaryTransition h last ∧ exoticTransition revocable h last := by
  obtain ⟨proxy,rev,_,frame⟩ := after_clear h fn obj ne active
  constructor
  · intro id cell old plain
    by_cases isFn : id = f
    · subst id
      cases Option.some.inj (found.symm.trans old)
      exact ⟨_,rev,by simp [family,tag],Preserves.refl _⟩
    by_cases isP : id = p
    · subst id
      cases Option.some.inj (present.symm.trans old)
      simp [ordinary,family,active] at plain
    exact ⟨_,(frame id isFn isP).trans old,rfl,Preserves.refl _⟩
  · intro id cell old special
    by_cases isFn : id = f
    · subst id
      cases Option.some.inj (found.symm.trans old)
      simp [exotic,ordinary,family,tag] at special
    by_cases isP : id = p
    · subst id
      cases Option.some.inj (present.symm.trans old)
      refine ⟨_,proxy,by simp [family,active],?_⟩
      simp only [active]
      exact ⟨_,active,rfl,rfl,.inr ⟨allowed,rfl⟩⟩
    exact unchanged ((frame id isFn isP).trans old) revocable

end Ecma262.Runtime.ProxyAudit
