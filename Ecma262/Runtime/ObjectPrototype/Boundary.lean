module

public import Ecma262.Runtime.ObjectPrototype.Reentry

@[expose] public section

namespace Ecma262.Runtime.ObjectPrototype
open ReferenceRecords ObjectPublic
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {h f : Heap} {o : ObjectId} {c : Cell}
    {out : Outcome Value} {b e w : Bool} {v : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- A direct data property with a non-String value falls back to the
slot-based tag. A String, including an empty one, replaces it. -/
theorem public_tag (ins : Installed r h) (found : h.objects o = some c)
    (ordinary : c.flavor = .ordinary) (plain : c.typedArray = none)
    (own : c.base.own (.sym r.tagSymbol) = some ⟨.data v w,e,b⟩) (args : List Value) :
    Runs dispatch h (publicCall r (.proto .toString) (.object o) args) f out ↔
      render (choose c false v) h f out := by
  obtain ⟨fn,_,bridge⟩ := ObjectPrototype.toString (initial := initial) (opts := opts)
    (host := host) (policy := policy) ins (.object o) args
  let start := enter h r fn
  have seen : start.objects o = some c := found
  have arr : ∀ m result, method dispatch o .isArray start m result ↔
      m = start ∧ result = .ok false := by
    intro m result
    rw [←run_invoke,run,StringInstances.invoke_iff seen (p := .done false) (by
      simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody])]
    exact ArrayInstances.done_iff
  have get : TemplateAudit.Exact dispatch start
      (invoke o (.get (.sym r.tagSymbol) (.object o))) start v :=
    ProxyAudit.exact_data seen (by
      simp [ecmaDispatch,runtimeDispatch,ordinary,plain,objectDispatch,ordinaryBody]) own _
  have body : ∀ mid result, display dispatch r (.object o) start mid result ↔
      render (choose c false v) start mid result := by
    intro mid result
    simp only [display,objectFor,followed_success]
    rw [after_array arr seen]
    simp only [followed,
      ←run_invoke,run,show ∀ m result,
        Runs dispatch start (invoke o (.get (.sym r.tagSymbol) (.object o))) m result ↔
        m = start ∧ result = .ok v from get]
    grind
  rw [bridge]
  cases out with
  | ok x =>
    change (∃ mid, display dispatch r (.object o) start mid (.ok x) ∧
      f = {mid with contexts := h.contexts}) ↔ _
    simp only [body,render]
    constructor
    · rintro ⟨_,⟨rfl,rest⟩,rfl⟩; exact ⟨rfl,rest⟩
    · rintro ⟨rfl,rest⟩; exact ⟨start,⟨rfl,rest⟩,rfl⟩
  | error err =>
    simp only [ArrayPublic.observe,← show start = enter h r fn from rfl,body,render]
    grind

theorem extend (ins : Installed r h) (fresh : h.objects o = none) (d : Cell) :
    Installed r (h.set o d) := ObjectPublic.Installed.set_fresh ins fresh d

def tagged (r : Realm) (s : JSString) : Cell :=
  {base := (Ordinary.create none).put (.sym r.tagSymbol) ⟨.data (.string s) true,true,true⟩}

/-- An exact boundary at the installed method. One extra unit of tag
would make the concatenation unrepresentable. The draft prescribes
no abrupt completion for that case. -/
theorem boundary (ins : Installed r h) (fresh : h.objects o = none) :
    ∃ short long : JSString, short.val.length = 2^53-10 ∧ long.val.length = 2^53-9 ∧
      (∃ text : JSString, text.val.length = 2^53-1 ∧
        Runs dispatch (h.set o (tagged r short))
          (publicCall r (.proto .toString) (.object o) []) (h.set o (tagged r short))
          (.ok (.string text))) ∧
      (∀ last result, ¬ Runs dispatch (h.set o (tagged r long))
        (publicCall r (.proto .toString) (.object o) []) last result) := by
  have existsString (n : Nat) (bound : n < 2^53) : ∃ s : JSString, s.val.length = n :=
    ⟨⟨List.replicate n 65,by rw [List.length_replicate]; exact bound⟩,List.length_replicate⟩
  obtain ⟨short,sm⟩ := existsString (2^53-10) (by decide)
  obtain ⟨long,lg⟩ := existsString (2^53-9) (by decide)
  have call (s : JSString) (last : Heap) (result : Outcome Value) :
      Runs dispatch (h.set o (tagged r s)) (publicCall r (.proto .toString) (.object o) [])
        last result ↔ render s (h.set o (tagged r s)) last result := by
    have own : (tagged r s).base.own (.sym r.tagSymbol) =
        some ⟨.data (.string s) true,true,true⟩ := by simp [tagged,Ordinary.put]
    exact public_tag (extend ins fresh _) (Heap.get_set ..) rfl rfl own _
  have len : (units short).length = 2^53-1 := by rw [units_length,sm]
  let text : JSString := ⟨units short,by rw [len]; decide⟩
  refine ⟨short,long,sm,lg,⟨text,len,(call ..).mpr ⟨rfl,text,rfl,rfl⟩⟩,?_⟩
  intro last result
  rw [call]
  apply overflow
  rw [lg]
  decide

end Ecma262.Runtime.ObjectPrototype
