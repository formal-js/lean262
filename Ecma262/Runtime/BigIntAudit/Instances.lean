module

public import Ecma262.Runtime.BigIntAudit.Public

@[expose] public section

namespace Ecma262.Runtime.BigIntAudit
open StandardObjects
open WeakConstructors (Entry enter wrap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r caller : Realm} {h mid final : Heap} {fn err o : ObjectId}
  {op : Method} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv value bits radix : Value} {w : Nat} {z : Int} {base : Radix}


open ReferenceRecords

def instanceCell (r : Realm) (z : Int) : Cell :=
  {base := Ordinary.create (some r.bigintProto), primitive := some (.bigint z)}

theorem boxing :
    Runs δ h (toObject r (.bigint z)) final out ↔
      ∃ id, h.objects id = none ∧ final = h.set id (instanceCell r z) ∧ out = .ok id := by
  change run δ (alloc (instanceCell r z)) _ _ _ ↔ _
  rw [run_alloc]
  rfl

theorem instance_shape (r : Realm) (z : Int) :
    (instanceCell r z).flavor = .ordinary ∧
    (instanceCell r z).base.prototype = some r.bigintProto ∧
    (instanceCell r z).primitive = some (.bigint z) ∧
    ∀ k, (instanceCell r z).base.own k = none := by
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem Installed.inheritMethod (installed : Installed r h) (proto : OnPrototype op)
    (box : h.objects o = some (instanceCell r z)) (recv : Value) :
    ∃ fn, Runs (ecmaDispatch caller opts host policy) h
      (invoke o (.get (.str op.name) recv)) h (.ok (.object fn)) ∧ Link r h op fn := by
  obtain ⟨fn,link⟩ := installed.methods op
  obtain ⟨c,live,f,t,_⟩ := installed.prototype
  have atProto : op.target r = r.bigintProto := by rcases proto with rfl|rfl|rfl <;> rfl
  have data := link.1
  simp only [atProto,own,live,Option.bind_some] at data
  refine ⟨_,?_,link⟩
  refine .step (.invoke box (body := ordinaryGet o (.str op.name) recv) rfl ?_) .done
  refine .step (.invoke box (body := .done none) rfl .done) ?_
  refine .step (.invoke box (body := .done (some r.bigintProto)) rfl .done) ?_
  refine .step (.invoke live (body := ordinaryGet r.bigintProto (.str op.name) recv) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,f,t,objectDispatch,ordinaryBody]
  refine .step (.invoke live (body := .done (c.base.own (.str op.name))) ?_ .done) ?_
  · simp [ecmaDispatch,runtimeDispatch,f,t,objectDispatch,ordinaryBody]
  rw [data]
  exact .done

theorem Installed.allocate (installed : Installed r h) (space : h.objects o = none) (z : Int) :
    Installed r (h.set o (instanceCell r z)) := by
  let last := h.set o (instanceCell r z)
  have preserve {i c} (found : h.objects i = some c) : last.objects i = some c := by
    have ne : i ≠ o := by rintro rfl; rw [space] at found; contradiction
    exact (Heap.get_other _ _ _ _ ne).trans found
  have prop {i k value} (found : own h i k = some value) : own last i k = some value := by
    unfold own at *
    cases live : h.objects i with
    | none => rw [live] at found; contradiction
    | some c => rw [preserve live]; rw [live] at found; exact found
  obtain ⟨_,live,p⟩ := installed.prototype
  obtain ⟨_,ctor,q⟩ := installed.ctor.function
  refine ⟨prop installed.global,⟨⟨_,preserve ctor,q⟩,prop installed.ctor.back⟩,prop installed.tag,
    ⟨_,preserve live,p⟩,?_⟩
  intro op
  obtain ⟨_,desc,entry⟩ := installed.methods op
  exact ⟨_,prop desc,entry.after (Heap.get_other _ _ _ _ (entry.fresh_ne space))⟩

/-- The inherited method obtained by a primitive property access is also the
one found on its freshly created wrapper. Both receivers carry the same
BigInt value, while the common prototype itself has no such slot. -/
theorem Installed.unboxed (installed : Installed r h) (space : h.objects o = none) (z : Int)
    (args : List Value) :
    let d := ecmaDispatch caller opts host policy
    let last := h.set o (instanceCell r z)
    ∃ fn, Runs d h (getV r (.bigint z) (key "valueOf")) last (.ok (.object fn)) ∧
      Runs d last (get o (key "valueOf")) last (.ok (.object fn)) ∧
      Runs d last (call (.object fn) (.bigint z) args) last (.ok (.bigint z)) ∧
      Runs d last (call (.object fn) (.object o) args) last (.ok (.bigint z)) := by
  intro d last
  have post := installed.allocate space z
  have box : last.objects o = some (instanceCell r z) := Heap.get_set ..
  have inherited := post.inheritMethod (caller := caller) (opts := opts) (policy := policy)
    (host := host) (op := .valueOf) (.inr (.inl rfl)) box
  obtain ⟨fn,primitive,link⟩ := inherited (.bigint z)
  obtain ⟨g,wrapper,link'⟩ := inherited (.object o)
  have eq := Option.some.inj (link.1.symm.trans link'.1)
  have ids : fn = g := by simpa [StandardObjects.Attributes.data] using eq
  subst g
  have run : Runs d h (toObject r (.bigint z)) last (.ok o) := boxing.mpr ⟨_,space,rfl,rfl⟩
  refine ⟨_,Runs.bind_normal run primitive,wrapper,link.observed_iff.mpr ?_,link.observed_iff.mpr ?_⟩
  · exact ⟨enter last r fn,.inl ⟨_,z,⟨rfl,rfl⟩,rfl,rfl⟩,rfl⟩
  · exact ⟨enter last r fn,.inl ⟨_,z,Prototype.receiver_ok.mpr
      ⟨rfl,.inr ⟨o,_,rfl,box,rfl⟩⟩,rfl,rfl⟩,rfl⟩

end Ecma262.Runtime.BigIntAudit
