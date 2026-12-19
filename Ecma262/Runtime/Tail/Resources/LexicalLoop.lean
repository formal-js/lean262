module

public import Ecma262.Runtime.Tail.Resources.LexicalStep

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Lexical
open Effects (released)
open TemplateAudit (Exact)

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {δ : Dispatch} {h f : Heap} {opts : ScriptSyntax.Options} {table : Table opts}
    {fn to value : ObjectId} {a : Arrow opts} {out : Outcome Value}
    {initial : Realm} {host : Host} {policy : Option Sort.Policy}

local notation "machine" => ecmaDispatch initial opts host policy

/-- Save the suspended caller once, before the first lexical arrow
enters. Every iteration performs a fresh ordinary activation. -/
def execute (table : Table opts) (fn : ObjectId) : Program Value := do
  let saved ← Program.issue .contexts
  let result ← (Program.repeatFrom fn (step table)).capture
  Program.issue (.replaceContexts saved)
  Program.endWith result

theorem execute_iff :
    Runs δ h (execute table fn) f out ↔
      ∃ m, Repeats δ h fn (step table) m out ∧ f = atStack m h.contexts := by
  have read : Exact δ h (Program.issue .contexts) h h.contexts := by
    intro last result
    exact ⟨EnvironmentRecords.issued,by rintro ⟨rfl,rfl⟩;exact .step .contexts .done⟩
  simp only [execute,Bind.bind,ProxyAudit.exact_bind read,ZipAudit.inspect_iff,
    Conventions.repeat_iff]
  constructor
  · rintro ⟨m,res,seq,restore⟩
    cases restore with
    | step c k =>
      obtain ⟨rfl,rfl⟩ := HostLayer.startup c
      cases k
      exact ⟨m,seq,rfl⟩
  · rintro ⟨m,seq,rfl⟩
    exact ⟨m,out,seq,.step .replaceContexts .done⟩

theorem Bound.stop_repeat (b : Bound table h fn a value) (stop : a.tail = false) :
    Repeats δ h fn (step table) f out ↔
      ∃ id it, Fresh h id it ∧ f = a.ready (short h) fn id it ∧ out = .ok (.object value) := by
  constructor
  · intro steps
    cases steps with
    | stop ran =>
      obtain ⟨id,it,free,rfl,eq⟩ := (b.stop_step stop).mp ran
      cases eq; exact ⟨_,_,free,rfl,rfl⟩
    | more ran _ | abrupt ran =>
      obtain ⟨_,_,_,_,eq⟩ := (b.stop_step stop).mp ran
      cases eq
  · rintro ⟨id,it,free,rfl,rfl⟩
    exact .stop ((b.stop_step stop).mpr ⟨_,_,free,rfl,rfl⟩)

theorem Bound.more_repeat (b : Bound table h fn a to) (tail : a.tail = true)
    (live : ∃ c, h.objects to = some c ∧ c.callable = true) :
    Repeats δ h fn (step table) f out ↔
      ∃ id it, Fresh h id it ∧ Repeats δ (released (a.ready (short h) fn id it))
        to (step table) f out := by
  constructor
  · intro steps
    cases steps with
    | stop ran | abrupt ran =>
      obtain ⟨_,_,_,_,eq⟩ := (b.call_step tail live).mp ran
      cases eq
    | more ran rest =>
      obtain ⟨id,it,free,rfl,eq⟩ := (b.call_step tail live).mp ran
      cases eq; exact ⟨_,_,free,rest⟩
  · rintro ⟨id,it,free,rest⟩
    exact .more ((b.call_step tail live).mpr ⟨_,_,free,rfl,rfl⟩) rest

theorem swap (h : Heap) (t u : ContextStack) (a : Arrow opts) (fn it : ObjectId) (id : EnvId) :
    atStack (a.ready (short (atStack h t)) fn id it) u = atStack (a.ready h fn id it) u := by
  simp only [atStack,short,Arrow.ready,CallableAudit.afterSetup,CallableAudit.frame,
    InvariantAudit.Callable.push,Heap.storeFrame,Heap.set,EnvironmentRecords.store]
  rfl

theorem swap_release (h : Heap) (t : ContextStack) (a : Arrow opts)
    (fn it : ObjectId) (id : EnvId) :
    let old := released (a.ready h fn id it)
    let small := released (a.ready (short (atStack h t)) fn id it)
    atStack old small.contexts = small :=
  (swap h t _ a fn it id).symm

/-- The stack parameter is independent because this fragment resolves
lexical this in the heap and never queries the caller. On entry the
callee frame still carries its own origin and realm. The quantified
fresh choices ensure equality of the entire non-stack heap, including
the allocated environment and the argument list iterator at every call. -/
theorem Path.compare (p : Path table h fn n value) (stack : ContextStack) :
    Runs machine h (target fn) f out ↔
      ∃ m, Repeats machine (atStack h stack) fn (step table) m out ∧
        f = atStack m h.contexts := by
  induction n generalizing h fn f stack with
  | zero =>
    cases p with
    | @last _ _ a b stop =>
      rw [b.stop stop]
      simp only [(b.shorter stack).stop_repeat stop]
      constructor
      · rintro ⟨id,it,free,rfl,rfl⟩
        exact ⟨_,⟨id,it,free,rfl,rfl⟩,(swap h stack _ a fn it id).symm⟩
      · rintro ⟨_,⟨id,it,free,rfl,rfl⟩,rfl⟩
        exact ⟨id,it,free,swap h stack _ a fn it id,rfl⟩
  | succ n ih =>
    cases p with
    | @call _ _ _ to a b tail rest =>
      rw [b.forward tail rest]
      simp only [(b.shorter stack).more_repeat tail rest.live]
      constructor
      · rintro ⟨id,it,last,free,run,rfl⟩
        let old := released (a.ready h fn id it)
        let small := released (a.ready (short (atStack h stack)) fn id it)
        have next : Path table old to n value := rest.grows (free.grows a fn _)
        obtain ⟨m,steps,eq⟩ := (ih next small.contexts).mp run
        rw [swap_release h stack a fn it id] at steps
        rw [eq]
        exact ⟨m,⟨id,it,free,steps⟩,rfl⟩
      · rintro ⟨m,⟨id,it,free,steps⟩,rfl⟩
        let old := released (a.ready h fn id it)
        let small := released (a.ready (short (atStack h stack)) fn id it)
        have next : Path table old to n value :=
          rest.grows ((show Fresh h id it from free).grows a fn _)
        exact ⟨id,it,atStack m old.contexts,free,
          (ih next small.contexts).mpr ⟨m,by rw [swap_release h stack a fn it id];exact steps,rfl⟩,rfl⟩

/-- Exact finite execution equivalence, with no fuel or preselected
allocation sequence. A failure of freshness on either side cannot be
replaced by a manufactured language exception. -/
theorem Path.equivalent (p : Path table h fn n value) :
    Runs machine h (target fn) f out ↔ Runs machine h (execute table fn) f out := by
  rw [execute_iff]
  exact p.compare h.contexts

end Ecma262.Runtime.Tail.Resources.Lexical
