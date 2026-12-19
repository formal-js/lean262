module

public import Ecma262.Runtime.SymbolAudit.Calls
public import Ecma262.Runtime.SymbolAudit.Known

@[expose] public section

namespace Ecma262.Runtime.SymbolAudit
open WeakConstructors (enter)
open Identity

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {r t caller : Realm} {h m f : Heap} {fn g : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv v : Value} {s : SymbolId} {k : JSString} {δ : Dispatch}

def insert (h : Heap) (k : JSString) (s : SymbolId) : Heap :=
  {h.addSymbol s (some k) with registry := h.registry ++ [⟨k,s⟩]}

def byName (h : Heap) (k : JSString) := h.registry.find? fun e => e.key == k
def bySymbol (h : Heap) (s : SymbolId) := h.registry.find? fun e => e.symbol == s

def Intern (h : Heap) (k : JSString) (s : SymbolId) (f : Heap) : Prop :=
  (byName h k = some ⟨k,s⟩ ∧ f = h) ∨
    (byName h k = none ∧ h.freshSymbol s ∧ f = insert h k s)

theorem intern_iff : Runs δ h (symbolFor r (.string k)) f (.ok v) ↔
    ∃ s, v = .symbol s ∧ Intern h k s f := by
  constructor
  · intro run
    obtain ⟨s,eq,cases⟩ := symbolFor_cases run
    exact ⟨s,Except.ok.inj eq,cases⟩
  · rintro ⟨s,rfl,(⟨known,rfl⟩|⟨absent,fresh,rfl⟩)⟩
    · exact symbol_for_reuses r _ s k known
    · unfold byName at absent
      refine .step .registry ?_
      simp only [Program.bind,absent]
      exact .step (.register fresh absent) .done

theorem split_intern (r : Realm) (v : Value) :
    symbolFor r v = (interpret (toJSString r.options v)).bind (fun k => symbolFor r (.string k)) :=
  rfl

/-- Conversion, including reentrant calls, precedes *all* registry reads.
Every hit or miss is decided in the heap the conversion left behind. -/
theorem At.intern (entry : At r h .intern fn) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f (.ok v) ↔
    ∃ m k s after,
      Runs (ecmaDispatch caller opts host policy) (enter h r fn)
        (interpret (toJSString r.options (argument args 0))) m (.ok k) ∧
      Intern m k s after ∧ v = .symbol s ∧ f = {after with contexts := h.contexts} := by
  rw [entry.ok]
  simp only [action,split_intern r (argument args 0),Conventions.question_iff]
  constructor
  · rintro ⟨after,(⟨m,key,converted,registered⟩|⟨_,_,bad⟩),back⟩
    · obtain ⟨s,eq,chosen⟩ := intern_iff.mp registered
      exact ⟨m,key,s,after,converted,chosen,eq,back⟩
    · contradiction
  · rintro ⟨m,key,s,after,converted,chosen,eq,back⟩
    exact ⟨after,.inl ⟨m,key,converted,intern_iff.mpr ⟨s,eq,chosen⟩⟩,back⟩

theorem At.intern_error (entry : At r h .intern fn) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f (.error e) ↔
      ∃ m after raw, Runs (ecmaDispatch caller opts host policy) (enter h r fn)
        (interpret (toJSString r.options (argument args 0))) m (.error raw) ∧
        CollectionAbrupt.Published r m raw after e ∧ f = {after with contexts := h.contexts} := by
  rw [entry.abrupt]
  simp only [action,split_intern r (argument args 0),Conventions.question_iff]
  constructor
  · rintro ⟨m,after,raw,(⟨_,_,_,hit⟩|⟨err,raised,eq⟩),published,back⟩
    · obtain ⟨_,bad,_⟩ := symbolFor_cases hit
      contradiction
    · cases eq
      exact ⟨_,_,_,raised,published,back⟩
  · rintro ⟨m,after,raw,raised,published,back⟩
    exact ⟨m,after,raw,.inr ⟨raw,raised,rfl⟩,published,back⟩

theorem At.keyFor (entry : At r h .keyFor fn) (s : SymbolId) (tail : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv (.symbol s :: tail)) h
      (.ok (((bySymbol h s).map fun e => Value.string e.key).getD .undefined)) := by
  apply entry.normal
  refine .step .registry ?_
  change Runs _ _ (.done (((bySymbol h s).map RegistryEntry.key).map Value.string |>.getD .undefined)) _ _
  cases bySymbol h s <;> exact .done

/-- The keyFor operation does not call thisSymbolValue or coerce an
object. In particular, a freshly boxed Symbol is rejected here. -/
theorem At.badKeyFor (entry : At r h .keyFor fn) (bad : ∀ s, argument args 0 ≠ .symbol s)
    (free : h.objects err = none) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      (h.set err (errorCell (r.errorProto (.native .typeError)))) (.error (.thrown (.object err))) := by
  apply entry.typeError _ free
  unfold action
  generalize eq : argument args 0 = x at *
  cases x <;> first | exact .done | exact (bad _ rfl).elim

/-- An entry is visible in *both* search directions in a coherent
registry. This does not identify fresh symbols by their description. -/
theorem reverse_hit (valid : Valid h) (hit : byName h k = some ⟨k,s⟩) :
    bySymbol h s = some ⟨k,s⟩ := by
  have mem := List.mem_of_find?_eq_some hit
  unfold bySymbol
  cases found : h.registry.find? (fun e => e.symbol == s) with
  | none => exact (List.find?_eq_none.mp found _ mem (by simp)).elim
  | some e =>
    have same := List.find?_some found
    simp only [beq_iff_eq] at same
    have key := valid.reverseKey e (List.mem_of_find?_eq_some found) _ mem same
    cases e
    simp_all only

structure Linked (h : Heap) (k : JSString) (s : SymbolId) : Prop where
  hit : byName h k = some ⟨k,s⟩
  reverse : bySymbol h s = some ⟨k,s⟩
  used : h.symbolAllocated s = true
  description : h.symbolDescriptions s = some k

theorem Intern.link (step : Intern h k s f) (valid : Valid h) :
    Valid f ∧ Linked f k s ∧ f.objects = h.objects := by
  have result : Valid f ∧ byName f k = some ⟨k,s⟩ ∧ f.objects = h.objects := by
    rcases step with ⟨hit,rfl⟩|⟨miss,fresh,rfl⟩
    · exact ⟨valid,hit,rfl⟩
    · refine ⟨valid.fresh fresh miss,?_,rfl⟩
      unfold byName at *
      simp only [insert,List.find?_append,miss]; simp
  obtain ⟨ok,hit,same⟩ := result
  have mem := List.mem_of_find?_eq_some hit
  exact ⟨ok,⟨hit,reverse_hit ok hit,ok.allocated _ mem,ok.description _ mem⟩,same⟩

theorem Linked.later {p : Program α} (link : Linked h k s) (run : Runs δ h p f out) :
    Linked f k s := by
  obtain ⟨more,eq⟩ := run.history.registry
  change h.registry ++ more = f.registry at eq
  obtain ⟨used,desc⟩ := run.history.symbols s link.used
  obtain ⟨name,symbol,_,written⟩ := link
  refine ⟨?_,?_,used,desc.trans written⟩
  · unfold byName at *
    rw [←eq,List.find?_append,name]; rfl
  · unfold bySymbol at *
    rw [←eq,List.find?_append,symbol]; rfl

theorem At.internString (entry : At r h .intern fn) (tail : List Value) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv (.string k :: tail)) f
      (.ok (.symbol s)) ↔ Intern h k s f := by
  rw [entry.intern]
  constructor
  · rintro ⟨m,key,t,after,convert,choice,equal,rfl⟩
    cases equal
    change Runs _ _ (.done k) _ _ at convert
    cases convert
    rcases choice with ⟨hit,rfl⟩|⟨absent,fresh,rfl⟩
    · exact .inl ⟨hit,rfl⟩
    · exact .inr ⟨absent,fresh,rfl⟩
  · rintro (⟨hit,rfl⟩|⟨absent,fresh,rfl⟩)
    · exact ⟨_,k,s,_,.done,.inl ⟨hit,rfl⟩,rfl,rfl⟩
    · exact ⟨_,k,s,_,.done,.inr ⟨absent,fresh,rfl⟩,rfl,rfl⟩

/-- The methods in another realm see the same key and identity even
after arbitrary intervening executions, including abrupt exits. Only the
later realm's public methods must still be installed at observation time. -/
theorem other_realm {p : Program α} (valid : Valid h) (entry : At r h .intern fn)
    (first : Runs (ecmaDispatch caller opts host policy) h
      (call (.object fn) recv (.string k :: args)) m (.ok (.symbol s)))
    (later : Runs δ m p f out) (other : Installed t f) (receiver : Value) :
    let d := ecmaDispatch caller opts host policy
    Linked f k s ∧
      (∃ intern, Runs d f (get t.symbolConstructor (key "for")) f (.ok (.object intern)) ∧
        Runs d f (call (.object intern) receiver [.string k]) f (.ok (.symbol s))) ∧
      (∃ lookup, Runs d f (get t.symbolConstructor (key "keyFor")) f (.ok (.object lookup)) ∧
        Runs d f (call (.object lookup) receiver [.symbol s]) f (.ok (.string k))) ∧
      Runs d f (canBeHeldWeakly (.symbol s)) f (.ok false) := by
  intro d
  have linked := (((entry.internString args).mp first).link valid).2.1.later later
  obtain ⟨intern,front⟩ := other.methods .intern
  obtain ⟨lookup,back⟩ := other.methods .keyFor
  refine ⟨linked,⟨intern,front.get other (by decide),(front.internString []).mpr (.inl ⟨linked.hit,rfl⟩)⟩,
    ⟨lookup,back.get other (by decide),?_⟩,registered_not_weak f s _ linked.reverse⟩
  have read := back.keyFor (caller := caller) (opts := opts) (host := host) (policy := policy)
    (recv := receiver) s []
  rw [linked.reverse] at read
  exact read

theorem known_not_registered (known : Known r h) (valid : Valid h)
    {row} (member : row ∈ wellKnownSymbols r) :
    bySymbol h row.2.1 = none ∧ language h (.symbol row.2.1) = true ∧
      h.symbolDescriptions row.2.1 = some row.2.2 := by
  obtain ⟨bound,_,desc⟩ := known row member
  have privateName : registered h row.2.1 = false := (valid.privateNames _ bound).2
  refine ⟨?_,by simp [language,privateName],desc⟩
  simp only [registered,List.any_eq_false] at privateName
  exact List.find?_eq_none.mpr (by simpa using privateName)

/-- For a well-known symbol the public keyFor result is undefined.
Even a registry symbol named *exactly* like its description is distinct. -/
theorem disjoint (known : Known r h) (valid : Valid h) (installed : Installed t h)
    {row} (member : row ∈ wellKnownSymbols r) (receiver : Value) :
    let d := ecmaDispatch caller opts host policy
    (∃ lookup, Runs d h (get t.symbolConstructor (key "keyFor")) h (.ok (.object lookup)) ∧
      Runs d h (call (.object lookup) receiver [.symbol row.2.1]) h (.ok .undefined)) ∧
    ∀ intern, At t h .intern intern →
      ∀ f s, Runs d h (call (.object intern) receiver [.string row.2.2]) f (.ok (.symbol s)) →
        row.2.1 ≠ s ∧ f.symbolDescriptions s = f.symbolDescriptions row.2.1 := by
  intro d
  obtain ⟨absent,_,desc⟩ := known_not_registered known valid member
  obtain ⟨lookup,back⟩ := installed.methods .keyFor
  refine ⟨⟨lookup,back.get installed (by decide),?_⟩,?_⟩
  · have read := back.keyFor (caller := caller) (opts := opts) (host := host) (policy := policy)
      (recv := receiver) row.2.1 []
    rw [absent] at read
    exact read
  · intro intern front f s run
    obtain ⟨ok,link,_⟩ := ((front.internString []).mp run).link valid
    obtain ⟨none,_,same⟩ := known_not_registered (known.later run) ok member
    refine ⟨?_,link.description.trans same.symm⟩
    intro eq
    rw [eq,link.reverse] at none
    contradiction

end Ecma262.Runtime.SymbolAudit
