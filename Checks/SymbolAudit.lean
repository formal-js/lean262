import Ecma262.Runtime.SymbolAudit

namespace Checks.SymbolAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.SymbolAudit
open WeakConstructors (enter)
open CollectionKeys.Methods

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {r t caller : Realm} {h : Heap} {o fn err : ObjectId} {c : Cell}
  {s : SymbolId} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch caller opts host policy

/-- With Symbol.for itself as @@toPrimitive, ToString first interns
the hint "string", then rejects the primitive Symbol returned by the
recursive call. The inner insertion survives the outer TypeError. -/
theorem reentrant (entry : At r h .intern fn)
    (found : h.objects o = some c) (plain : c.flavor = .ordinary) (typed : c.typedArray = none)
    (hook : c.base.own (.sym r.options.toPrimitiveSymbol) =
      some (StandardObjects.Attributes.data {} (.object fn)))
    (valid : Identity.Valid h) (absent : byName h (lit "string") = none)
    (free : h.freshSymbol s) (space : h.objects err = none) :
    let after := SymbolAudit.insert h (lit "string") s
    let last := after.set err (errorCell (r.errorProto (.native .typeError)))
    Runs dispatch h (call (.object fn) .undefined [.object o]) last (.error (.thrown (.object err))) ∧
    Linked last (lit "string") s := by
  intro after last
  let start := enter h r fn
  let inserted := SymbolAudit.insert start (lit "string") s
  have entry' : At r start .intern fn := entry.later rfl
  have read : Runs dispatch start (get o (.sym r.options.toPrimitiveSymbol)) start
      (.ok (.object fn)) := by
    refine .step (.invoke found (body := ordinaryGet o (.sym r.options.toPrimitiveSymbol)
      (.object o)) ?_ ?_) .done
    · simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,typed,ordinaryBody]
    refine .step (.invoke found (body := .done
      (some (StandardObjects.Attributes.data {} (.object fn)))) ?_ .done) .done
    simp [ecmaDispatch,runtimeDispatch,objectDispatch,plain,typed,ordinaryBody,hook]
  have inner : Runs dispatch start (call (.object fn) (.object o) [.string Hint.string.text])
      inserted (.ok (.symbol s)) :=
    (entry'.internString []).mpr (.inr ⟨absent,free,rfl⟩)
  obtain ⟨_,live,_,_,callable,_⟩ := entry'.2.live
  change Runs _ _ (Program.bind (Runtime.read fn) (fun c => if c.callable then
      invoke fn (.call (.object o) [.string Hint.string.text]) else .raise .typeError)) _ _ at inner
  rw [read_at live,callable,ite_eq_left rfl] at inner
  have conversion : Runs dispatch start (interpret (toJSString r.options (.object o))) inserted
      (.error (.fault .typeError)) := by
    apply Runs.bind_normal read
    refine .step (.read live) ?_
    simp only [Program.bind,callable]
    apply Runs.bind_normal inner
    exact .done
  have choice : Intern h (lit "string") s after := .inr ⟨absent,free,rfl⟩
  obtain ⟨hit,back,used,desc⟩ := (choice.link valid).2.1
  exact ⟨entry.intern_error.mpr ⟨_,_,_,conversion,⟨err,space,rfl,rfl⟩,rfl⟩,⟨hit,back,used,desc⟩⟩

/-- A wrapper is accepted by the prototype conversion hook even with
an object as hint. It is rejected as a keyFor argument without unboxing. -/
theorem incompatible_key (installed : Installed r h) (fresh : h.objects o = none)
    (space : h.objects err = none) (different : err ≠ o) (s : SymbolId) :
    let after := box r h o s
    Runs dispatch h (toObject r (.symbol s)) after (.ok o) ∧
    (∃ hook, At r after .primitive hook ∧
      Runs dispatch after (call (.object hook) (.object o) [.object o]) after (.ok (.symbol s))) ∧
    ∃ lookup, At r after .keyFor lookup ∧
      Runs dispatch after (call (.object lookup) .undefined [.object o])
        (after.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  intro after
  obtain ⟨hook,entry⟩ := installed.methods .primitive
  obtain ⟨lookup,key⟩ := installed.methods .keyFor
  have recv : Receiver after (.object o) s :=
    .boxed (c := Instances.wrapper r.symbolProto (.symbol s)) (Heap.get_set ..) rfl
  exact ⟨.step (.alloc fresh) .done,⟨hook,entry.boxed fresh s,
    (entry.boxed fresh s).value (.inr rfl) recv _⟩,lookup,key.boxed fresh s,
    (key.boxed fresh s).badKeyFor (by intro _ bad; cases bad)
      ((Heap.get_other _ _ _ _ different).trans space)⟩

/-- The maximal description itself is legal but cannot be wrapped in
eight extra code units by SymbolDescriptiveString. No run can truncate
the value or manufacture an exception. -/
theorem string_boundary (installed : Installed r h) (valid : Identity.Valid h)
    (unused : h.freshSymbol s) (text : JSString) (full : text.val.length = 2^53 - 1) :
    let after := h.addSymbol s (some text)
    Runs dispatch h (call (.object r.symbolConstructor) .undefined [.string text]) after
      (.ok (.symbol s)) ∧
    ∃ method, At r after .string method ∧
      ¬∃ f out, Runs dispatch after (call (.object method) (.symbol s)) f out := by
  intro after
  obtain ⟨made,_,desc,_⟩ := SymbolAudit.fresh (caller := caller) (opts := opts) (host := host)
    (policy := policy) installed valid unused (some text) .undefined
  obtain ⟨method,entry⟩ := installed.methods .string
  have atAfter : At r after .string method := entry.later rfl
  refine ⟨made,method,atAfter,?_⟩
  rw [atAfter.string_domain .primitive]
  change ¬(((h.addSymbol s (some text)).symbolDescriptions s).getD JSString.empty).val.length + 8 < _
  rw [desc]
  simp [full]


/-- With no explicit argument, Symbol.for interns the string
"undefined". Both methods in another realm see the very same entry. -/
theorem no_argument (one : Installed r h) (two : Installed t h)
    (valid : Identity.Valid h) (absent : byName h (lit "undefined") = none)
    (free : h.freshSymbol s) :
    let name := lit "undefined"
    let after := SymbolAudit.insert h name s
    (∃ fn, Runs dispatch h (get r.symbolConstructor (key "for")) h (.ok (.object fn)) ∧
      Runs dispatch h (call (.object fn) .undefined) after (.ok (.symbol s))) ∧
    Identity.Valid after ∧
    (∃ fn, Runs dispatch after (get t.symbolConstructor (key "for")) after (.ok (.object fn)) ∧
      Runs dispatch after (call (.object fn) .null [.string name]) after (.ok (.symbol s))) ∧
    (∃ fn, Runs dispatch after (get t.symbolConstructor (key "keyFor")) after (.ok (.object fn)) ∧
      Runs dispatch after (call (.object fn) .null [.symbol s]) after (.ok (.string name))) := by
  intro name after
  obtain ⟨fn,entry⟩ := one.methods .intern
  have choice : Intern h name s after := .inr ⟨absent,free,rfl⟩
  obtain ⟨ok,link,same⟩ := choice.link valid
  have live := two.unchanged same
  obtain ⟨next,front⟩ := live.methods .intern
  obtain ⟨last,back⟩ := live.methods .keyFor
  refine ⟨⟨fn,entry.get one (by decide),?_⟩,ok,
    ⟨next,front.get live (by decide),(front.internString []).mpr (.inl ⟨link.hit,rfl⟩)⟩,
    ⟨last,back.get live (by decide),?_⟩⟩
  · exact entry.intern.mpr ⟨enter h r fn,name,s,_,.done,.inr ⟨absent,free,rfl⟩,rfl,rfl⟩
  · have result := back.keyFor (caller := caller) (opts := opts) (host := host) (policy := policy)
      (recv := .null) s []
    rw [link.reverse] at result
    exact result

end Checks.SymbolAudit
