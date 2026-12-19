module

public import Ecma262.Runtime.Invariants.Methods
public import Ecma262.NumberRendering.Shortest

@[expose] public section

namespace Ecma262.Runtime.Invariants

/-- Array index names are taken from own properties alone. In particular,
an index inherited from another array does not bound this array's length. -/
def arrayObject (c : Cell) : Prop :=
  c.flavor = .array ∧ c.typedArray = none ∧ c.callable = false ∧ c.constructor = false ∧
  ∃ n w, arrayLength c n w ∧
    ∀ k i, Ordinary.arrayIndex k = some i → c.base.own k ≠ none → i < n

theorem new_array (proto : Option ObjectId) (n : Nat) (bound : n < 2^32) :
    arrayObject {base := arrayBase proto n, flavor := .array} := by
  refine ⟨rfl,rfl,rfl,rfl,n,true,⟨bound,array_new_length _ _⟩,?_⟩
  intro k i index present
  by_cases same : k = lengthKey
  · subst k
    have absent : Ordinary.arrayIndex lengthKey = none := by decide +kernel
    rw [absent] at index
    contradiction
  · simp [arrayBase,Ordinary.put,same,Ordinary.create] at present

/-- Numeric names of code units extend up to 2^53 - 2, beyond the
last array index. They use decimal digits without a leading zero. -/
def unitName (s : JSString) (i : Fin s.val.length) : Key :=
  .str ⟨digits decimal i.val, by
    have hi := Nat.lt_trans i.isLt s.property
    have size := Number.Rendering.digits_length_le decimal i.val 16 (by decide)
      (Nat.lt_trans hi (by decide))
    exact Nat.lt_of_le_of_lt size (by decide)⟩

def unitProperty (s : JSString) (i : Fin s.val.length) : Property :=
  ⟨.data (.string ⟨[s.val[i]],by simp⟩) false,true,false⟩

/-- The query must have a run and every run must give the same answer.
A missing dispatch rule cannot witness a virtual String property. -/
def fixedOwn (δ : Dispatch) (h : Heap) (o : ObjectId) (k : Key) (p : Property) : Prop :=
  Runs δ h (invoke o (.own k)) h (.ok (some p)) ∧
  ∀ finish result, Runs δ h (invoke o (.own k)) finish result →
    finish = h ∧ result = .ok (some p)

def stringObject (δ : Dispatch) (h : Heap) (o : ObjectId) (c : Cell) (s : JSString) : Prop :=
  h.objects o = some c ∧ c.flavor = .string s ∧ c.typedArray = none ∧
  c.callable = false ∧ c.constructor = false ∧
  fixedOwn δ h o lengthKey ⟨.data (.number (Number.ofInt s.val.length)) false,false,false⟩ ∧
  ∀ i, fixedOwn δ h o (unitName s i) (unitProperty s i)

/-- Flavor.bound stores all three bound slots instead of FunctionSlots.
Both target callability and the conditional Construct method matter. -/
def boundFunction (h : Heap) (c : Cell) : Prop :=
  ∃ target thisArg args fn, c.flavor = .bound target thisArg args ∧
    h.objects target = some fn ∧ fn.callable = true ∧
    c.typedArray = none ∧ c.callable = true ∧ c.constructor = fn.constructor ∧
    c.homeObject = none ∧ c.privateMethods = [] ∧ c.fields = []

theorem new_bound (h : Heap) (target : ObjectId) (fn : Cell)
    (live : h.objects target = some fn) (callable : fn.callable = true)
    (proto : Option ObjectId) (thisArg : Value) (args : List Value) :
    boundFunction h {
      base := Ordinary.create proto, flavor := .bound target thisArg args,
      callable := true, constructor := fn.constructor} :=
  ⟨target,thisArg,args,fn,rfl,live,callable,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The pair is present at creation. The absence case in Flavor.proxy
represents both null slots simultaneously, never a half-revoked proxy. -/
def activeProxy (h : Heap) (c : Cell) : Prop :=
  ∃ target handler t a, c.flavor = .proxy (some (target,handler)) ∧
    h.objects target = some t ∧ h.objects handler = some a ∧ c.typedArray = none ∧
    c.callable = t.callable ∧ c.constructor = (t.callable && t.constructor)

def proxyTransition (revocable : Prop) (c c' : Cell) : Prop :=
  ∃ slots, c.flavor = .proxy slots ∧ c'.callable = c.callable ∧ c'.constructor = c.constructor ∧
    (c'.flavor = .proxy slots ∨ (revocable ∧ c'.flavor = .proxy none))

theorem new_proxy (h : Heap) (target handler : ObjectId) (t a : Cell)
    (found : h.objects target = some t) (found' : h.objects handler = some a) :
    activeProxy h {
      base := Ordinary.create none,flavor := .proxy (some (target,handler)),
      callable := t.callable, constructor := t.callable && t.constructor} :=
  ⟨target,handler,t,a,rfl,found,found',rfl,rfl,rfl⟩

theorem revoked_stays_revoked (r : Prop) (c c' : Cell) (was : c.flavor = .proxy none)
    (ok : proxyTransition r c c') : c'.flavor = .proxy none := by
  obtain ⟨slots,prev,_,_,next⟩ := ok
  rw [was] at prev
  cases prev
  exact next.elim id And.right

/-- The slot remains unchanged even on an extensible object. The method
itself compares against the observable prototype (immutableReference). -/
def immutablePrototypeTransition (c c' : Cell) : Prop :=
  c.flavor = .immutablePrototype ∧ c'.flavor = .immutablePrototype ∧
  c'.base.prototype = c.base.prototype

/-- The TypeError for revocation is independent of the trap, arguments,
and flags. Call and Construct are included when they are supported. -/
theorem revoked_all (r : Realm) (h : Heap) (o : ObjectId) (c : Cell)
    (live : h.objects o = some c) (revoked : c.flavor = .proxy none)
    (m : Method α) (supported : hasMethod c m = true) :
    Runs (objectDispatch r) h (invoke o m) h (.error (.fault .typeError)) := by
  refine .step (.invoke live (body := .raise .typeError) ?_ .done) .done
  simp only [objectDispatch,revoked]
  cases m <;> first | rfl | contradiction

end Ecma262.Runtime.Invariants
