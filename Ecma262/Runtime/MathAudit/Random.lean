module

public import Ecma262.Runtime.MathAudit.Dispatch

@[expose] public section

namespace Ecma262.Runtime.MathAudit
open WeakConstructors (enter wrap)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {initial r s : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host} {fn other : ObjectId}
  {args : List Value} {recv : Value} {out : Outcome Value}
  {source : Math.RandomStreams Nat}

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The current caller, receiver, argument list and enclosing realm do not
select the sequence. It belongs to the realm creating the function. -/
theorem Random.call_iff (link : Random r h fn) :
    Runs dispatch h (call (.object fn) recv args) final out ↔
    ∃ src, host.random = some src ∧ final = sampled h r.identity ∧
      out = .ok (.number (src.stream r.identity (h.randomCounts r.identity))) := by
  rw [WeakConstructors.Entry.call_iff link]
  constructor
  · intro run
    cases run with
    | step get run =>
      obtain ⟨rfl,rfl⟩ := command get
      cases run with
      | step push run =>
        obtain ⟨rfl,rfl⟩ := command push
        cases run with
        | step pick run =>
          obtain ⟨src,available,rfl,rfl⟩ := command pick
          cases run with
          | step pop run =>
            obtain ⟨rfl,rfl⟩ := command pop
            cases run
            exact ⟨src,available,rfl,rfl⟩
  · rintro ⟨src,available,rfl,rfl⟩
    exact .step .contexts (.step .replaceContexts
      (.step (.random (source := src) available) (.step .replaceContexts .done)))

theorem Random.unavailable (link : Random r h fn) (missing : host.random = none) :
    ¬ Runs dispatch h (call (.object fn) recv args) final out := by
  intro run
  obtain ⟨src,available,_⟩ := link.call_iff.mp run
  rw [missing] at available
  contradiction

theorem Random.range (link : Random r h fn)
    (run : Runs dispatch h (call (.object fn) recv args) final out) :
    ∃ n : Number, out = .ok (.number n) ∧ Math.negative n = false ∧
      n.lessThan Number.one = some true := by
  obtain ⟨src,_,_,eq⟩ := link.call_iff.mp run
  exact ⟨_,eq,src.range _ _⟩

def advance (h : Heap) (k n : Nat) : Heap :=
  {h with randomCounts := fun j => if j = k then h.randomCounts j + n else h.randomCounts j}

theorem advance_zero (h : Heap) (k : Nat) : advance h k 0 = h := by
  have f : (fun j => if j = k then h.randomCounts j + 0 else h.randomCounts j) = h.randomCounts := by
    funext j; simp
  unfold advance
  rw [f]

theorem advance_succ (h : Heap) (k n : Nat) :
    advance (sampled h k) k n = advance h k (n+1) := by
  have f : (fun j => if j = k then (sampled h k).randomCounts j + n else (sampled h k).randomCounts j)
      = fun j => if j = k then h.randomCounts j + (n+1) else h.randomCounts j := by
    funext j; by_cases eq : j = k <;> simp [eq,sampled,Nat.add_assoc,Nat.add_comm 1 n]
  unfold advance
  rw [f]
  rfl

theorem Random.kept {g : Heap} (link : Random r h fn) (same : g.objects = h.objects) :
    Random r g fn := by
  obtain ⟨c,live,rest⟩ := link.live
  exact ⟨c,same ▸ live,rest⟩

def samples (src : Math.RandomStreams Nat) (k start : Nat) : Nat → List Number
  | 0 => []
  | n+1 => src.stream k start :: samples src k (start+1) n

/-- Each step is a fresh public call to the very same function. -/
inductive Calls (δ : Dispatch) (fn : ObjectId) :
    Heap → List (Value × List Value) → Heap → List Number → Prop
  | nil : Calls δ fn start [] start []
  | cons (first : Runs δ start (call (.object fn) receiver arguments) m (.ok (.number x)))
      (more : Calls δ fn m calls g xs) : Calls δ fn start ((receiver,arguments)::calls) g (x::xs)

theorem Random.calls_iff (link : Random r h fn) (available : host.random = some source)
    (events : List (Value × List Value)) :
    Calls dispatch fn h events final values ↔
    final = advance h r.identity events.length ∧
    values = samples source r.identity (h.randomCounts r.identity) events.length := by
  induction events generalizing h values with
  | nil =>
    rw [List.length_nil,advance_zero,samples]
    exact ⟨fun run => by cases run; exact ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by subst final values; exact .nil⟩
  | cons pair more ih =>
    obtain ⟨recv,args⟩ := pair
    have next : Random r (sampled h r.identity) fn := link.kept rfl
    rw [List.length_cons,samples,← advance_succ]
    have inc : (sampled h r.identity).randomCounts r.identity = h.randomCounts r.identity + 1 := by
      simp [sampled]
    rw [← inc]
    constructor
    · intro all
      cases all with
      | cons first rest =>
        obtain ⟨src,provided,rfl,eq⟩ := link.call_iff.mp first
        cases available.symm.trans provided
        cases eq
        obtain ⟨e,t⟩ := (ih next).mp rest
        exact ⟨e,congrArg (_ :: ·) t⟩
    · rintro ⟨after,eq⟩
      subst values
      exact .cons (link.call_iff.mpr ⟨_,available,rfl,rfl⟩) ((ih next).mpr ⟨after,rfl⟩)

theorem sample_last (src : Math.RandomStreams Nat) (k start i : Nat) :
    (samples src k start (i+1))[i]? = some (src.stream k (start+i)) := by
  induction i generalizing start with
  | zero => rfl
  | succ i ih =>
    rw [samples,List.getElem?_cons_succ,ih]
    rw [show start + 1 + i = start + (i+1) by omega]

/-- A finite distinguishing experiment exists, although the condition on
the implementation imposes no fixed upper bound on its length. All calls
of the first sequence actually precede the calls of the second sequence
in a common heap. They may be issued from the same caller realm. -/
theorem Random.different (a : Random r h fn) (b : Random s h other)
    (ne : r.identity ≠ s.identity)
    (startA : h.randomCounts r.identity = 0) (startB : h.randomCounts s.identity = 0)
    (available : host.random = some source) :
    ∃ n m g xs ys,
      Calls dispatch fn h (List.replicate n (.undefined,[])) m xs ∧
      Calls dispatch other m (List.replicate n (.undefined,[])) g ys ∧ xs ≠ ys := by
  obtain ⟨i,diff⟩ := source.distinct _ _ ne
  let ev : List (Value × List Value) := List.replicate (i+1) (.undefined,[])
  let m := advance h r.identity (i+1)
  have next : Random s m other := b.kept rfl
  have same : m.randomCounts s.identity = 0 := by simp [m,advance,ne.symm,startB]
  refine ⟨i+1,m,advance m s.identity (i+1),samples source r.identity 0 (i+1),
    samples source s.identity 0 (i+1),(a.calls_iff available ev).mpr ?_,
    (next.calls_iff available ev).mpr ?_,?_⟩
  · simp only [ev,m,List.length_replicate,startA,and_self]
  · simp only [ev,List.length_replicate,same,and_self]
  · intro eq
    have last := congrArg (fun xs : List Number => xs[i]?) eq
    simp only [sample_last,Nat.zero_add,Option.some.injEq] at last
    exact diff last

end Ecma262.Runtime.MathAudit
