module

public import Ecma262.Runtime.FunctionDefinitionAudit.Declaration

@[expose] public section

namespace Ecma262.Runtime.FunctionDefinitionAudit
open Grammar
open ArrowAudit (nameUnits)
variable {h final : Heap} {ctx : ExecutionContext} {t : OrdinaryFunctionSyntax}
  {name : Key ⊕ PrivateName} {env : EnvId} {priv : Option PrivateEnv} {fn : ObjectId}

/-- The externally visible own properties and the captured slots, including
the prototype's back reference for ordinary constructors. -/
structure Properties (h : Heap) (ctx : ExecutionContext) (t : OrdinaryFunctionSyntax)
    (env : EnvId) (priv : Option PrivateEnv) (fn : ObjectId) (s : JSString)
    (final : Heap) (c : Cell) : Prop where
  found : final.objects fn = some c
  captured : c.flavor = .function (slots h ctx t false env priv)
  realm : c.realm = some ctx.realm
  inherits : c.base.prototype = some (proto ctx t)
  callable : c.callable = true
  constructorFlag : c.constructor = !t.asynchronous
  length : c.base.own lengthKey =
    some ⟨.data (.number (Number.ofInt (expectedArgumentCount t.params))) false,false,true⟩
  functionName : c.base.own (key "name") = some ⟨.data (.string s) false,false,true⟩
  ordinary : t.asynchronous = false → c.constructorKind = .base ∧
    ∃ p, h.objects p = none ∧ fn ≠ p ∧ final.objects p = some (prototype ctx.realm fn) ∧
      c.base.own (key "prototype") = some ⟨.data (.object p) true,false,false⟩ ∧
      (prototype ctx.realm fn).base.own (key "constructor") =
        some ⟨.data (.object fn) true,false,true⟩
  async : t.asynchronous = true → c.base.own (key "prototype") = none

theorem Built.envs (proof : Built h ctx t name env priv fn final) : final.envs = h.envs := by
  obtain ⟨_,s,_,done⟩ := proof
  unfold Finish at done
  split at done
  · cases done; rfl
  · obtain ⟨_,_,_,rfl⟩ := done; rfl

theorem Built.observe (proof : Built h ctx t name env priv fn final) :
    ∃ (s : JSString) (c : Cell), s.val = nameUnits h name ∧ Properties h ctx t env priv fn s final c := by
  obtain ⟨_,s,units,done⟩ := proof
  unfold Finish at done
  cases a : t.asynchronous <;> rw [a] at done
  · obtain ⟨p,fresh,ne,rfl⟩ := done
    have free : h.objects p = none := by
      unfold installed created at fresh
      rwa [Heap.get_other _ _ _ _ ne.symm,Heap.get_other _ _ _ _ ne.symm,
        Heap.get_other _ _ _ _ ne.symm] at fresh
    refine ⟨s,constructorCell (closure h ctx t env priv s) p,units,Heap.get_set ..,rfl,rfl,rfl,rfl,
      by rw [a]; rfl,rfl,rfl,fun _ => ⟨rfl,p,free,ne,?_,rfl,rfl⟩,by simp [a]⟩
    unfold constructed
    rw [Heap.get_other _ _ _ _ ne.symm,Heap.get_set]
  · cases done
    exact ⟨s,closure h ctx t env priv s,units,Heap.get_set ..,rfl,rfl,rfl,rfl,by rw [a]; rfl,
      rfl,rfl,by simp [a],fun _ => rfl⟩

theorem Built.string {s : JSString} (proof : Built h ctx t (.inl (.str s)) env priv fn final) :
    ∃ c, Properties h ctx t env priv fn s final c := by
  obtain ⟨s',c,units,observed⟩ := proof.observe
  rw [show s = s' from Subtype.ext units.symm]
  exact ⟨c,observed⟩

theorem Built.async {s : JSString} (yes : t.asynchronous = true) (free : h.objects fn = none) :
    Built h ctx t (.inl (.str s)) env priv fn (installed h ctx t env priv fn s) :=
  ⟨free,s,rfl,by rw [Finish,yes]; rfl⟩

theorem Built.ordinary {s : JSString} (no : t.asynchronous = false) (free : h.objects fn = none)
    (fresh : h.objects p = none) (ne : fn ≠ p) :
    Built h ctx t (.inl (.str s)) env priv fn
      (constructed (installed h ctx t env priv fn s) ctx.realm fn (closure h ctx t env priv s) p) := by
  refine ⟨free,s,rfl,?_⟩
  rw [Finish,no]
  refine ⟨p,?_,ne,rfl⟩
  unfold installed created
  rw [Heap.get_other _ _ _ _ ne.symm,Heap.get_other _ _ _ _ ne.symm,
    Heap.get_other _ _ _ _ ne.symm,fresh]

end Ecma262.Runtime.FunctionDefinitionAudit
