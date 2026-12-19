module

public import Ecma262.Runtime.StringIterators.Step

@[expose] public section

namespace Ecma262.Runtime.StringIterators
open ContainerIterators
open Enumeration (hasDone)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-- A trace has one public call per yielded string, then a final public
call reporting exhaustion. All the results are retained in its end heap. -/
inductive Walk (δ : Dispatch) (r owner : Realm) (fn g : ObjectId) :
    Nat → Heap → List JSString → Heap → Prop where
  | stop (run : Runs δ h (call (.object fn) (.object g) []) f (.ok (.object ⟨n⟩)))
      (result : f.objects ⟨n⟩ = some (hasDone owner .undefined true)) :
      Walk δ r owner fn g n h [] f
  | more (run : Runs δ h (call (.object fn) (.object g) []) mid (.ok (.object ⟨n⟩)))
      (result : mid.objects ⟨n⟩ = some (hasDone r (.string a) false))
      (retained : f.objects ⟨n⟩ = some (hasDone r (.string a) false))
      (tail : Walk δ r owner fn g (n+1) mid rest f) : Walk δ r owner fn g n h (a :: rest) f

/-- A choice of fresh locations, independent of the input string. -/
def Space (h : Heap) (n : Nat) : Prop := ∀ i, n ≤ i → h.objects ⟨i⟩ = none

variable {δ : Dispatch} {h mid f : Heap} {g fn ctor id : ObjectId} {s a : JSString}
  {i j n : Nat} {xs : List JSString}
  {r caller owner : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

theorem Walk.atIndex (w : Walk δ r owner fn g n h xs f) (i : Nat) (bound : i ≤ xs.length) :
    f.objects ⟨n+i⟩ = some (match xs[i]? with
      | some a => hasDone r (.string a) false
      | none => hasDone owner .undefined true) := by
  induction w generalizing i with
  | stop _ result =>
    have : i = 0 := by simp at bound;exact bound
    subst i;exact result
  | @more _ _ n _ _ _ _ _ retained _ ih =>
    cases i with
    | zero => exact retained
    | succ i =>
      rw [show n + i.succ = n+1+i by omega,List.getElem?_cons_succ]
      exact ih i (by simpa using bound)

theorem Effect.keep (e : Effect h f g id) (free : h.objects id = none) : Unchanged h f g :=
  fun z _ diff live => (e.other z diff (decidedFresh free live)).trans live

theorem Effect.space (e : Effect h f g ⟨n⟩) (live : h.objects g = some c) (room : Space h n) :
    Space f (n+1) := by
  intro j more
  have empty := room j (by omega)
  exact (e.other _ (decidedFresh empty live).symm (by intro eq;cases eq;omega)).trans empty

theorem retained (same : Unchanged h f g) (sep : fn ≠ g)
    (ok : Installed h fn owner .stringNext) : Installed f fn owner .stringNext := by
  obtain ⟨c,present,rest⟩ := ok.live
  exact ⟨c,same fn c sep present,rest⟩

theorem drive (method : Installed h fn owner .stringNext) (active : Active r s h g i)
    (sep : fn ≠ g) (room : Space h n) (words : remaining s i = xs) :
    ∃ f, Walk (ecmaDispatch caller opts host policy) r owner fn g n h xs f ∧
      Finished r f g ∧ Unchanged h f g ∧ f.contexts = h.contexts ∧ Space f (n+xs.length+1) := by
  induction xs generalizing h i n with
  | nil =>
    have free := room n (Nat.le_refl n)
    obtain ⟨run,done,result,effect⟩ := finish (caller := caller) (opts := opts) (host := host)
      (policy := policy) method active (empty words) free []
    exact ⟨_,.stop run result,done,effect.keep free,effect.stack,effect.space active.live room⟩
  | cons a rest ih =>
    obtain ⟨j,hit,tail,lt,_⟩ := step words
    have free := room n (Nat.le_refl n)
    obtain ⟨mid,run,next,result,effect⟩ := advance (caller := caller) (opts := opts)
      (host := host) (policy := policy) method active hit lt free []
    have same := effect.keep free
    obtain ⟨f,walk,done,preserve,stack,space⟩ :=
      ih (retained same sep method) next (effect.space active.live room) tail
    have kept := preserve _ _ (decidedFresh free active.live).symm result
    refine ⟨f,.more run result kept walk,done,?_,stack.trans effect.stack,?_⟩
    · exact fun z c diff live => preserve z c diff (same z c diff live)
    · rw [List.length_cons,show n+(rest.length+1)+1=n+1+rest.length+1 by omega]
      exact space

/-- Construct an entire traversal through actual dispatch. Every code
point gives one result string. The first and the repeated done results
are created in the realm of the next method. -/
theorem full (factory : Installed h ctor r .stringIter) (method : Installed h fn owner .stringNext)
    (s : JSString) (free : h.objects g = none) (clean : h.generators g = none)
    (room : Space h n) (below : g.id < n) :
    let δ := ecmaDispatch caller opts host policy
    let words := (UTF16.stringToCodePoints s).map chunk
    let last : ObjectId := ⟨n + words.length + 1⟩
    ∃ initial f final,
      Runs δ h (call (.object ctor) (.string s) []) initial (.ok (.object g)) ∧
      Walk δ r owner fn g n initial words f ∧ Finished r f g ∧
      Runs δ f (call (.object fn) (.object g) []) final (.ok (.object last)) ∧
      final.objects last = some (hasDone owner .undefined true) ∧ Finished r final g ∧
      final.contexts = h.contexts := by
  intro δ words last
  obtain ⟨run,active⟩ := create (caller := caller) (opts := opts) (host := host)
    (policy := policy) factory s free clean []
  have sep : fn ≠ g := by obtain ⟨_,live,_⟩ := method.live;exact decidedFresh free live
  have same : Unchanged h (created r s h g) g :=
    fun _ _ diff live => (h.get_other _ _ _ diff).trans live
  have start : Space (created r s h g) n := by
    intro i hi
    have apart : ObjectId.mk i ≠ g := by intro eq;cases eq;exact Nat.not_le_of_gt below hi
    exact (h.get_other _ _ _ apart).trans (room i hi)
  have next := retained same sep method
  obtain ⟨f,walk,done,other,stack,left⟩ := drive (caller := caller) (opts := opts) (host := host)
    (policy := policy) next active sep start (traversal s).1
  obtain ⟨againRun,completed,got⟩ := again (caller := caller) (opts := opts) (host := host)
    (policy := policy) (id := last) (retained other sep next) done (left _ (Nat.le_refl _)) []
  exact ⟨_,f,_,run,walk,done,againRun,got,completed,stack⟩

end Ecma262.Runtime.StringIterators
