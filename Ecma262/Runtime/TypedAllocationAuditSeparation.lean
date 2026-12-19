module

public import Ecma262.Runtime.TypedAllocationAuditHistory
public import Ecma262.Runtime.TypedConstructors

@[expose] public section

namespace Ecma262.Runtime.TypedAllocationAudit
open WeakContinuity.Extended
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {h f : Heap} {p : Program α} {out : Outcome α}
    {o i : ObjectId} {es : List Event}

open TypedConstructors
variable {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {e : Buffer.Element} {nt proto src : ObjectId}
    {base middle : Heap} {flag : Bool} {args : List Value} {target : Option ObjectId}

theorem began (start : Begin δ r e nt o h middle flag) :
    h.objects o = none ∧ middle.objects o ≠ none := by
  obtain ⟨_,_,get,free,rfl⟩ := start
  exact ⟨fresh get free,by simp [Heap.get_set]⟩

/-- Arbitrary later work, including constructors re-entered from
@@iterator, next, length, or conversion callbacks, never allocates
the staged identity again. Any identity that was already present
before reading NewTarget.prototype is distinct from the result. -/
theorem reserved (start : Begin δ r e nt o h middle flag)
    (run : Recording.Runs @emit δ middle p f out es) :
    (∀ j, h.objects j ≠ none → o ≠ j) ∧
    (∀ j ∈ es.filterMap created, o ≠ j) ∧ f.objects o ≠ none := by
  obtain ⟨free,used⟩ := began start
  obtain ⟨live,absent⟩ := present (replay run) used
  exact ⟨fun _ old eq => old (eq ▸ free),fun _ mem eq => absent (eq.symm ▸ mem),live⟩

theorem initialized (run : Initialize δ r ⟨o,e⟩ src args middle f)
    (used : middle.objects o ≠ none) : f.objects o ≠ none := by
  obtain ⟨c,_,tail⟩ := run
  split at tail
  · exact retained (typed_source_iff.mpr tail) used
  · split at tail
    · exact retained (buffer_iff.mpr tail) used
    · exact retained (elements_iff.mpr tail) used

theorem at_size {n : Nat} (start : Begin δ r e nt o h middle)
    (buffer : Backed δ r ⟨o,e⟩ n middle f) :
    h.objects o = none ∧ f.objects o ≠ none :=
  ⟨(began start).1,retained (backed_iff.mpr buffer) (began start).2⟩

theorem identity (run : Created δ r e nt args h f o) :
    h.objects o = none ∧ f.objects o ≠ none := by
  cases args with
  | nil =>
    obtain ⟨_,start,buffer⟩ := run
    exact at_size start buffer
  | cons first rest =>
    cases first
    case object src =>
      obtain ⟨_,start,init⟩ := run
      exact ⟨(began start).1,initialized init (began start).2⟩
    all_goals
      obtain ⟨_,_,_,coerce,start,buffer⟩ := run
      have result := at_size start buffer
      exact ⟨fresh coerce result.1,result.2⟩

local notation "dispatch" => ecmaDispatch initial opts host policy

/-- For every successful public TypedArray construction, including a
custom NewTarget, the returned identity is globally fresh relative to
the original heap. It is still occupied at return, and occurs exactly
once among *all* allocations in any recording of this invocation. -/
theorem constructed (ins : Record r h e)
    (run : Runs dispatch h (construct (r.typedConstructor e) args target) f (.ok o)) :
    h.objects o = none ∧ f.objects o ≠ none ∧
      ∀ log, Recording.Runs @emit dispatch h
        (construct (r.typedConstructor e) args target) f (.ok o) log →
        (log.filterMap created).Nodup ∧ o ∈ log.filterMap created := by
  obtain ⟨_,start,rfl⟩ := ins.creation_iff.mp run
  obtain ⟨free,live⟩ := identity start
  exact ⟨free,live,fun _ logged =>
    ⟨unique (replay logged),(new_iff (replay logged)).mpr ⟨free,live⟩⟩⟩

theorem apart (ins : Record r h e)
    (run : Runs dispatch h (construct (r.typedConstructor e) args target) f (.ok o))
    (previous : h.objects i ≠ none) : o ≠ i := by
  rintro rfl
  exact previous (constructed ins run).1

theorem nested (start : Begin δ r e nt o base middle flag)
    (callback : Runs δ middle p h out)
    (ins : Record r h other)
    (run : Runs dispatch h (construct (r.typedConstructor other) args target) f (.ok i)) :
    o ≠ i ∧ f.objects o ≠ none ∧ f.objects i ≠ none := by
  have old := retained callback (began start).2
  exact ⟨(apart ins run old).symm,retained run old,(constructed ins run).2.1⟩

end Ecma262.Runtime.TypedAllocationAudit
