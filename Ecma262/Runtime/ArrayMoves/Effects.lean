module

public import Ecma262.Runtime.OperatorsAudit.Binary
public import Ecma262.Runtime.DestructuringAudit.Fresh.Keys
public import Ecma262.Runtime.Flatten.Installation

@[expose] public section

namespace Ecma262.Runtime.ArrayMoves
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {o a : ObjectId} {i j : Nat} {v : Value} {k l : Key}

/-- Decimal rendering is a relation. It has no exceptional or heap effects. -/
def render (i : Nat) : Effect Key := fun h z result =>
  z = h ∧ ∃ s, Number.ToString (.ofInt i) decimal s ∧ result = .ok (.str s)

theorem run_index (i : Nat) : run δ (indexKey i) = render i := by
  funext h z result
  exact propext (DestructuringAudit.Fresh.index_run i δ h z)

def update (δ : Dispatch) (o : ObjectId) (m : Method Bool) : Effect Unit :=
  followed (method δ o m) fun ok => if ok then success () else failure .typeError

theorem update_ok :
    update δ o m h z (.ok ()) ↔ method δ o m h z (.ok true) := by
  simp only [update,followed_ok]
  constructor
  · rintro ⟨mid,(_|_),proof,rest⟩
    · cases rest.2
    · obtain ⟨rfl,_⟩ := rest; exact proof
  · exact fun w => ⟨_,true,w,rfl,rfl⟩

/-- A false response raises TypeError in the post-trap state, whereas
an abrupt response propagates the original exception. -/
theorem update_error :
    update δ o m h z (.error e) ↔ method δ o m h z (.error e) ∨
      (method δ o m h z (.ok false) ∧ e = .fault .typeError) := by
  rw [update,followed_error]
  apply or_congr_right
  constructor
  · rintro ⟨mid,(_|_),proof,rest⟩
    · obtain ⟨rfl,eq⟩ := rest; exact ⟨proof,Except.error.inj eq⟩
    · cases rest.2
  · rintro ⟨w,rfl⟩
    exact ⟨_,false,w,rfl,rfl⟩

def put (δ : Dispatch) (o : ObjectId) (k : Key) (v : Value) :=
  update δ o (.set k v (.object o))

theorem set_eq : run δ (Runtime.set o k v true) = put δ o k v := by
  simp only [Runtime.set,put,update,Bind.bind,run_bind,run_invoke]
  congr 1
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

theorem check_eq : run δ (checkSuccess (invoke o m)) = update δ o m := by
  simp only [checkSuccess,update,Bind.bind,run_bind,run_invoke]
  congr 1
  funext ok
  cases ok
  · exact run_raise _
  · exact run_done _

/-- A missing source still invokes Delete at the destination. Neither a
destination presence check nor an own-property check is performed. -/
def transfer (δ : Dispatch) (o : ObjectId) (src dst : Key) : Effect Unit :=
  followed (method δ o (.has src)) fun present =>
    if present then
      followed (method δ o (.get src (.object o))) (put δ o dst)
    else update δ o (.delete dst)

def move (δ : Dispatch) (o : ObjectId) (i j : Nat) : Effect Unit :=
  followed (render i) fun src =>
  followed (render j) fun dst =>
    transfer δ o src dst

theorem move_eq : run δ (ArrayFn.move o i j) = move δ o i j := by
  simp only [ArrayFn.move,move,transfer,Bind.bind,run_bind,run_index,hasProperty,
    run_invoke,run_if,Runtime.get,set_eq,deletePropertyOrThrow,check_eq]

def lookup (δ : Dispatch) (o : ObjectId) (k : Key) : Effect (Option Value) :=
  followed (method δ o (.has k)) fun present =>
    if present then followed (method δ o (.get k (.object o))) (fun v => success (some v))
    else success none

theorem read_eq : run δ (ArrayFn.readPresent o k) = lookup δ o k := by
  simp only [ArrayFn.readPresent,lookup,Bind.bind,run_bind,hasProperty,run_invoke,
    run_if,Runtime.get,pure,run_done]

def swap (δ : Dispatch) (o : ObjectId) (lower upper : Key) :
    Option Value → Option Value → Effect Unit
  | some x,some y => followed (put δ o lower y) fun _ => put δ o upper x
  | none,some y => followed (put δ o lower y) fun _ => update δ o (.delete upper)
  | some x,none => followed (update δ o (.delete lower)) fun _ => put δ o upper x
  | none,none => success ()

def reverseAt (δ : Dispatch) (o : ObjectId) (n i : Nat) : Effect Unit :=
  followed (render (n - i - 1)) fun upper =>
  followed (render i) fun lower =>
  followed (lookup δ o lower) fun lo =>
  followed (lookup δ o upper) fun hi =>
    swap δ o lower upper lo hi

def fillAt (δ : Dispatch) (o : ObjectId) (v : Value) (i : Nat) : Effect Unit :=
  followed (render i) fun k => put δ o k v

/-- toReversed reads even a missing source index with Get, never HasProperty.
Each result is defined as a fresh data property, not assigned via Set. -/
def cloneAt (δ : Dispatch) (o a : ObjectId) (n i : Nat) : Effect Unit :=
  followed (render (n - i - 1)) fun src =>
  followed (render i) fun dst =>
  followed (method δ o (.get src (.object o))) fun v =>
    update δ a (.defineOwn dst (dataDescriptor v))

end Ecma262.Runtime.ArrayMoves
