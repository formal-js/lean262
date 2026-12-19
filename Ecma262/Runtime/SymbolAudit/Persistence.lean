module

public import Ecma262.Runtime.Identity.Registry
public import Ecma262.Runtime.SymbolAudit.Registry
public import Ecma262.Runtime.FundamentalConstructors.Primitive

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open Identity
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r t caller : Realm} {h m f : Heap} {fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv v : Value} {s : SymbolId} {k : JSString} {δ : Dispatch}
  {p : Program α} {out : Outcome α}
local notation "dispatch" => ecmaDispatch caller opts host policy

private theorem pushed (ok : Valid h) (stack : ContextStack) :
    Valid {h with contexts := stack} :=
  ⟨ok.allocated,ok.description,ok.unique,ok.privateNames⟩

theorem no_key : bySymbol h s = none ↔ registered h s = false := by
  simp [bySymbol,registered,List.find?_eq_none]

theorem stable_key (used : h.symbolAllocated s = true) (run : Runs δ h p f out) :
    bySymbol f s = bySymbol h s := by
  cases hit : bySymbol h s with
  | none => exact no_key.mpr ((registered_stable used run).trans (no_key.mp hit))
  | some entry =>
    obtain ⟨more,eq⟩ := run.history.registry
    change h.registry ++ more = f.registry at eq
    unfold bySymbol at *
    rw [← eq,List.find?_append,hit]; rfl

/-- Any successful public call, including conversion of an object that
runs nested code, returns a symbol permanently linked to the converted key. -/
theorem At.intern_link (entry : At r h .intern fn) (ok : Valid h)
    (callRun : Runs dispatch h (call (.object fn) recv args) m (.ok v))
    (later : Runs δ m p f out) :
    Valid f ∧ ∃ g k s, v = .symbol s ∧
      Runs dispatch (enter h r fn) (interpret (toJSString r.options (argument args 0))) g (.ok k) ∧
      Linked f k s ∧ Runs δ f (canBeHeldWeakly (.symbol s)) f (.ok false) := by
  obtain ⟨g,k,s,after,converted,choice,rfl,back⟩ := entry.intern.mp callRun
  have initial : Valid (enter h r fn) := pushed ok _
  have link := (choice.link (initial.preserved converted)).2.1
  have retained : Linked m k s := by
    subst m
    exact ⟨link.hit,link.reverse,link.used,link.description⟩
  have final := retained.later later
  exact ⟨(ok.preserved callRun).preserved later,g,k,s,rfl,converted,final,
    registered_not_weak f s _ final.reverse⟩

open FundamentalConstructors (onCall entered boundary symbol_cases description)

theorem symbol_call (entry : FundamentalConstructors.Installed r h .symbol) :
    Runs dispatch h (call (.object r.symbolConstructor) recv args) m (.ok v) ↔
      ∃ g d s, Runs dispatch (entered h r .symbol) (description r (argument args 0)) g (.ok d) ∧
        g.freshSymbol s ∧ m = {g.addSymbol s d with contexts := h.contexts} ∧ v = .symbol s := by
  obtain ⟨c,found,_,_,yes,_⟩ := entry.present
  let o := FundamentalConstructors.Kind.ctor .symbol r
  change Runs _ _ (Program.bind (read o) (fun c =>
    if c.callable then invoke o (.call recv args) else .raise .typeError)) _ _ ↔ _
  unfold o
  rw [CollectionKeys.Methods.read_at found,yes,ite_eq_left rfl]
  have inv := entry.invokeCall (initial := caller) (opts := opts) (host := host) (policy := policy)
    (recv := recv) (args := args) (final := m) (out := .ok v)
  dsimp only at inv
  rw [inv,boundary,
    GlobalAudit.restored]
  simp only [BufferConstructors.exposed_ok,symbol_cases,Except.ok.injEq,reduceCtorEq,
    and_false,exists_false,or_false]
  constructor
  · rintro ⟨_,⟨g,d,s,conv,free,rfl,rfl⟩,rfl⟩
    exact ⟨g,d,s,conv,free,rfl,rfl⟩
  · rintro ⟨g,d,s,conv,free,rfl,rfl⟩
    exact ⟨_,⟨g,d,s,conv,free,rfl,rfl⟩,rfl⟩

/-- Even when ToString called user code, a Symbol() result stays outside
the registry. Subsequent interning of its description cannot change it. -/
theorem unique_later (entry : FundamentalConstructors.Installed r h .symbol) (ok : Valid h)
    (made : Runs dispatch h (call (.object r.symbolConstructor) recv args) m (.ok v))
    (later : Runs δ m p f out) :
    Valid f ∧ ∃ s d, v = .symbol s ∧ h.symbolAllocated s = false ∧
      f.symbolAllocated s = true ∧ f.symbolDescriptions s = d ∧ bySymbol f s = none ∧
      Runs δ f (canBeHeldWeakly (.symbol s)) f (.ok true) ∧
      ∀ k t, byName f k = some ⟨k,t⟩ → s ≠ t := by
  have final := (ok.preserved made).preserved later
  obtain ⟨g,d,s,conv,free,rfl,rfl⟩ := (symbol_call entry).mp made
  have initial : Valid (entered h r .symbol) := pushed ok _
  have valid := initial.preserved conv
  have unused : h.symbolAllocated s = false := by
    cases used : h.symbolAllocated s with
    | false => rfl
    | true =>
      have old : (entered h r .symbol).symbolAllocated s = true := used
      have seen : g.symbolAllocated s = true := (conv.history.symbols s old).1
      rw [free.1] at seen
      contradiction
  have privateKey : bySymbol g s = none := by
    apply List.find?_eq_none.mpr
    intro e mem eq
    have conflict := valid.allocated e mem
    rw [beq_iff_eq.mp eq,free.1] at conflict
    contradiction
  let a := {g.addSymbol s d with contexts := h.contexts}
  have used : a.symbolAllocated s = true := by simp [a,Heap.addSymbol]
  obtain ⟨allocated,kept⟩ := later.history.symbols s used
  have miss : bySymbol f s = none := (stable_key used later).trans privateKey
  refine ⟨final,s,d,rfl,unused,allocated,kept.trans ?_,miss,?_,?_⟩
  · simp [Heap.addSymbol,Heap.history]
  · exact (weak_iff _).mpr ⟨rfl,by simp [language,no_key.mp miss]⟩
  · intro k t hit same
    subst t
    rw [reverse_hit final hit] at miss
    contradiction

end Ecma262.Runtime.SymbolAudit
