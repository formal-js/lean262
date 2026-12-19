module

public import Ecma262.Runtime.SymbolAudit.Box
public import Ecma262.Runtime.SymbolAudit.Registry
public import Ecma262.Runtime.SymbolAudit.Agreement
public import Ecma262.Runtime.FundamentalConstructors

@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open StandardObjects
open Identity (Valid)
open RealmStages (registerKeys)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {r t caller : Realm} {h m f : Heap} {o : ObjectId} {k : JSString} {s : SymbolId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

/-- Reading a well-known symbol uses the installed constant data
property on the actual intrinsic, including its runtime dispatch. -/
theorem Installed.constant (installed : Installed r h) {x : Row}
    (member : x ∈ wellKnownSymbols r) :
    Runs (ecmaDispatch caller opts host policy) h
      (get r.symbolConstructor (.str x.1)) h (.ok (.symbol x.2.1)) := by
  obtain ⟨c,live,_,flavor,_⟩ := installed.ctor.present
  change h.objects r.symbolConstructor = _ at live
  change c.flavor = .builtin .symbolCtor at flavor
  have prop := installed.symbols x member
  simp only [own,live,Option.bind] at prop
  refine .step (.invoke live (body := ordinaryGet r.symbolConstructor (.str x.1)
    (.object r.symbolConstructor)) ?_ ?_) .done
  · simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]
  refine .step (.invoke live (body := .done (some (StandardObjects.constant.data (.symbol x.2.1))))
    ?_ .done) .done
  simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody,prop]

/-- Two realms can have different layouts, options, constructor objects
and function owners. Their well-known symbol properties return exactly
the same identities on a common agent. -/
theorem common_constants {a b : Heap} {p : Program α} {later : Program β}
    (initial : Sound h) (one : Runs δ h (registerKeys r) a (.ok ()))
    (middle : Runs δ' a p b out) (two : Runs δ'' b (registerKeys t) m (.ok ()))
    (tail : Runs δ''' m later f result)
    (left : Installed r f) (right : Installed t f) {x : Row} (mem : x ∈ wellKnownSymbols r) :
    let d := ecmaDispatch caller opts host policy
    Runs d f (get r.symbolConstructor (.str x.1)) f (.ok (.symbol x.2.1)) ∧
    Runs d f (get t.symbolConstructor (.str x.1)) f (.ok (.symbol x.2.1)) ∧
    f.symbolDescriptions x.2.1 = some x.2.2 := by
  have known := (((opened initial one).later middle).later two).later tail
  have sharedRows := shared initial one middle two
  exact ⟨left.constant mem,right.constant (sharedRows ▸ mem),(known x mem).2.2⟩

/-- A non-registry symbol allocation leaves the registry valid, including
the reverse-direction search and well-known symbol separation invariants. -/
theorem ordinary (valid : Valid h) (fresh : h.freshSymbol s) (d : Option JSString) :
    Valid (h.addSymbol s d) ∧ bySymbol (h.addSymbol s d) s = none := by
  have ne (e) (mem : e ∈ h.registry) : e.symbol ≠ s := by
    intro eq
    have used := valid.allocated e mem
    rw [eq,fresh.1] at used
    contradiction
  refine ⟨⟨?_,?_,valid.unique,?_⟩,?_⟩
  · intro e mem
    simp [Heap.addSymbol,valid.allocated e mem]
  · intro e mem
    simp [Heap.addSymbol,ne e mem,valid.description e mem]
  · intro e mem
    obtain ⟨used,privateName⟩ := valid.privateNames e mem
    exact ⟨by simp [Heap.addSymbol,used],privateName⟩
  · exact List.find?_eq_none.mpr (fun e mem eq => ne e mem (beq_iff_eq.mp eq))

def arguments : Option JSString → List Value
  | none => []
  | some d => [.string d]

/-- Symbol() and Symbol(text) create fresh identities even if the
description is already a registry key. The description property and
keyFor observe that distinction through actual installed functions. -/
theorem fresh (installed : Installed r h) (valid : Valid h) (free : h.freshSymbol s)
    (d : Option JSString) (recv : Value) :
    let dispatch := ecmaDispatch caller opts host policy
    let after := h.addSymbol s d
    Runs dispatch h (call (.object r.symbolConstructor) recv (arguments d)) after (.ok (.symbol s)) ∧
    Valid after ∧ after.symbolDescriptions s = d ∧
    (∃ fn, At r after .description fn ∧
      Runs dispatch after (call (.object fn) (.symbol s)) after
        (.ok ((d.map Value.string).getD .undefined))) ∧
    (∃ fn, At r after .keyFor fn ∧
      Runs dispatch after (call (.object fn) recv [.symbol s]) after (.ok .undefined)) ∧
    Runs dispatch after (canBeHeldWeakly (.symbol s)) after (.ok true) := by
  intro dispatch after
  obtain ⟨getter,entry⟩ := installed.methods .description
  obtain ⟨keyFor,back⟩ := installed.methods .keyFor
  have same : after.objects = h.objects := rfl
  obtain ⟨ok,absent⟩ := ordinary valid free d
  have desc : after.symbolDescriptions s = d := by simp [after,Heap.addSymbol]
  refine ⟨?_,ok,desc,⟨getter,entry.later same,?_⟩,⟨keyFor,back.later same,?_⟩,?_⟩
  · apply installed.ctor.call.mpr
    apply FundamentalConstructors.success.mpr
    let start := FundamentalConstructors.entered h r .symbol
    refine ⟨start.addSymbol s d,FundamentalConstructors.symbol_cases.mpr
      (.inl ⟨start,d,s,?_,free,rfl,rfl⟩),rfl⟩
    cases d <;> exact .done
  · rw [←desc]
    exact (entry.later same).description .primitive []
  · have read := (back.later same).keyFor (caller := caller) (opts := opts) (host := host)
      (policy := policy) (recv := recv) s []
    rw [absent] at read
    exact read
  · refine .step .registry ?_
    unfold bySymbol at absent
    simp only [Program.bind,after,absent]
    exact .done


/-- Symbol allocation affects no object cell, in this realm or another. -/
theorem Installed.unchanged (before : Installed r h) (same : f.objects = h.objects) :
    Installed r f := by
  obtain ⟨c,live,owner,code,props⟩ := before.ctor.present
  obtain ⟨p,seen,rest⟩ := before.prototype
  refine ⟨⟨c,(congrFun same _).trans live,owner,code,?_⟩,⟨p,(congrFun same _).trans seen,rest⟩,
    ?_,?_,?_⟩
  · simpa only [FundamentalConstructors.Properties,own,same] using props
  · simpa only [own,same] using before.tag
  · intro row found
    simpa only [own,same] using before.symbols row found
  · intro op
    obtain ⟨fn,live⟩ := before.methods op
    exact ⟨fn,live.later same⟩

end Ecma262.Runtime.SymbolAudit
