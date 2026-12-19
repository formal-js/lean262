module

public import Ecma262.Runtime.ProxyAudit.Observation

@[expose] public section

namespace Ecma262.Runtime.ProxyAudit
open StandardObjects Invariants
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {r initial : Realm} {h final : Heap} {t u p : ObjectId} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Installed.extension (record : Installed r h)
    (same : ∀ o c, h.objects o = some c → final.objects o = some c) : Installed r final := by
  have entry {id code name n ctor} (fn : WeakConstructors.Entry r h id code name n ctor) :
      WeakConstructors.Entry r final id code name n ctor := by
    obtain ⟨_,live,rest⟩ := fn.live
    exact ⟨_,same _ _ live,rest⟩
  have fixed (k : Key) : own final r.proxyConstructor k = own h r.proxyConstructor k := by
    obtain ⟨_,live,_⟩ := record.ctor.live
    simp [own,same _ _ live,live]
  obtain ⟨id,yes,fn⟩ := record.revocable
  refine ⟨entry record.ctor,?_,(fixed _).trans record.absent,id,(fixed _).trans yes,entry fn⟩
  have global := record.global
  cases found : h.objects r.globalObject with
  | none => simp [own,found] at global
  | some c => simpa only [own,found,same _ _ found] using global

namespace Observation

def make (k : Key) (v : Value) : Program ObjectId := do
  let o ← ordinaryObjectCreate none
  definePropertyOrThrow o k ⟨.data (some v) (some false),some true,some false⟩
  let _ ← invoke o .prevent
  return o

def blank : Cell := {base := .create none}
def marked (k : Key) (v : Value) : Cell :=
  {base := blank.base.put k ⟨.data v false,true,false⟩}

def made (h : Heap) (o : ObjectId) (k : Key) (v : Value) : Heap :=
  ((h.set o blank).set o (marked k v)).set o {base := (marked k v).base.preventExtensions}

theorem make_run (fresh : h.objects p = none) (k : Key) (v : Value) :
    Runs dispatch h (make k v) (made h p k v) (.ok p) := by
  have seen := Heap.get_set h p blank
  have placed := Heap.get_set (h.set p blank) p (marked k v)
  refine .step (.alloc fresh) ?_
  exact .step (.invoke seen (body := saveChange p blank (true,(marked k v).base))
    rfl (.step (.write seen) .done))
    (.step (.invoke placed (body := saveChange p (marked k v)
      (true,(marked k v).base.preventExtensions)) rfl (.step (.write placed) .done)) .done)

theorem other (ne : u ≠ t) (k : Key) (v : Value) :
    (made h t k v).objects u = h.objects u := by
  simp only [made,Heap.get_other _ _ _ _ ne]

def setup : Program (ObjectId × ObjectId) := do
  let t ← make (key "x") .undefined
  let u ← make (key "getOwnPropertyDescriptor") (.number (.ofInt 1))
  return (t,u)

def ready (h : Heap) (t u : ObjectId) :=
  made (made h t (key "x") .undefined) u (key "getOwnPropertyDescriptor") (.number (.ofInt 1))

theorem prepare (record : Installed r h) (fresh : Fresh h p t u) :
    let start := ready h t u
    Runs dispatch h setup start (.ok (t,u)) ∧ Installed r start ∧ start.objects t = some target ∧
      start.objects u = some hooks ∧ start.objects p = none := by
  intro start
  have frame (i : ObjectId) (it : i ≠ t) (iu : i ≠ u) :
      start.objects i = h.objects i := (other iu _ _).trans (other it _ _)
  have first := make_run (initial := initial) (opts := opts) (host := host) (policy := policy)
    fresh.fn (key "x") .undefined
  have second := make_run (initial := initial) (opts := opts) (host := host) (policy := policy)
    ((other fresh.ofn (h := h) (key "x") .undefined).trans fresh.obj)
    (key "getOwnPropertyDescriptor") (.number (.ofInt 1))
  refine ⟨Runs.bind_normal first (Runs.bind_normal second .done),record.extension ?_,
    (other fresh.ofn.symm _ _).trans (Heap.get_set ..),Heap.get_set ..,
    (frame p fresh.fp.symm fresh.op.symm).trans fresh.proxy⟩
  intro i c old
  have ne (j) (free : h.objects j = none) : i ≠ j := by rintro rfl; simp [old] at free
  exact (frame i (ne _ fresh.fn) (ne _ fresh.obj)).trans old

/-- No preinstalled trap, special host action, or custom dispatch is
needed. Allocate and lock the two objects, call the public Proxy
constructor, then make the two closed-target observations. -/
theorem public_example (record : Installed r h) (fresh : Fresh h p t u) :
    let d := dispatch
    let start := ready h t u
    let finish := start.set p (CollectionConstructors.proxyCell t u target)
    Runs d h setup start (.ok (t,u)) ∧
    Runs d start (construct r.proxyConstructor [.object t,.object u]) finish (.ok p) ∧
    Example finish p t u ∧ Trace initial d (fun _ => False) finish (events finish p) finish ∧
    ¬essentialInvariants initial d finish := by
  obtain ⟨made,still,found,hook,free⟩ :=
    prepare (initial := initial) (opts := opts) (host := host) (policy := policy) record fresh
  obtain ⟨created,ok⟩ :=
    installed (initial := initial) (opts := opts) (host := host) (policy := policy) still found hook free
  exact ⟨made,created,ok,ok.execution,ok.separation.2⟩

end Observation
end Ecma262.Runtime.ProxyAudit
