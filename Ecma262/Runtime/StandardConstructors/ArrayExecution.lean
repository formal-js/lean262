module

public import Ecma262.Runtime.StandardConstructors.Array
public import Ecma262.Runtime.ErrorFamilies.Dispatch

@[expose] public section

namespace Ecma262.Runtime.StandardConstructors
open StandardObjects
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {k : Kind} {r caller : Realm} {h mid final : Heap} {o nt proto : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}

/-- Public Array invocation uses the active constructor as NewTarget.
The equivalence includes abrupt results, user effects, fresh identities
and realm restoration. -/
theorem Installed.array_equivalence (live : Installed r h .array)
    (recv : Value) (args : List Value) {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object r.arrayConstructor) recv args) final out ↔
    Runs (ecmaDispatch caller opts host policy) h (asValue (construct r.arrayConstructor args)) final out := by
  refine (live.call_iff recv args).trans ?_
  have wrap : active r .array (convert r args .array) =
      asValue (active r .array (create r r.arrayConstructor args .array)) :=
    ErrorFamilies.wrap r r.arrayConstructor _
  rw [wrap]
  unfold asValue
  simp only [Bind.bind,Conventions.question_iff]
  have same (last : Heap) (res : Outcome ObjectId) :
      Runs (ecmaDispatch caller opts host policy) h (construct r.arrayConstructor args) last res ↔
      Runs (ecmaDispatch caller opts host policy) h
        (active r .array (create r r.arrayConstructor args .array)) last res :=
    live.construct_iff args r.arrayConstructor
  simp only [same]

namespace Array
set_option exponentiation.threshold 2200
/-- The two components give the new length and the actual data elements.
A numeric single argument creates an array of holes. -/
def layout (args : List Value) : Option (Nat × List Value) :=
  match args with
  | [] => some (0,[])
  | [.number z] => if (Number.ofInt z.toUint32).sameValueZero z then some (z.toUint32,[]) else none
  | [v] => some (1,[v])
  | _ => if args.length < 2^32 then some (args.length,args) else none

theorem accepted (arrays : TemplateAudit.Arrays δ)
    (parent : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) (args : List Value) (ok : layout args = some (n,vs)) :
    ∃ last cell, Runs δ h (create r nt args .array) last (.ok o) ∧
      last.objects o = some cell ∧ Contents proto n vs cell := by
  match args with
  | [] =>
    cases ok
    refine ⟨_,_,?_,Heap.get_set mid o _,fresh r proto (by decide)⟩
    apply Runs.bind_normal parent
    exact .step (.alloc free) .done
  | [v] =>
    by_cases num : v.kind = .number
    · cases v <;> try contradiction
      rename_i z
      simp only [layout,ArrayInstances.valid_number] at ok
      split at ok
      · rename_i valid
        cases ok
        obtain ⟨done,contents⟩ := (numeric arrays z parent free).1 valid
        exact ⟨_,_,done,Heap.get_set ..,contents⟩
      · contradiction
    · have eq : layout [v] = some (1,[v]) := by cases v <;> first | rfl | contradiction
      rw [eq] at ok
      cases ok
      exact singleton arrays v num parent free
  | a :: b :: rest =>
    simp only [layout] at ok
    split at ok
    · rename_i small
      cases ok
      exact many arrays a b rest parent free small
    · contradiction

theorem rejected (arrays : TemplateAudit.Arrays δ)
    (parent : Runs δ h (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) (args : List Value) (bad : layout args = none) :
    ∃ last, Runs δ h (create r nt args .array) last (.error (.fault .rangeError)) ∧
      ∀ x, x ≠ o → mid.objects x = none → last.objects x = none := by
  match args with
  | [] => contradiction
  | [v] =>
    cases v <;> try contradiction
    rename_i z
    simp only [layout,ArrayInstances.valid_number] at bad
    split at bad
    · contradiction
    · rename_i invalid
      refine ⟨_,(numeric arrays z parent free).2 invalid,?_⟩
      intro x ne absent
      simp [Heap.set,ne,absent]
  | a :: b :: rest =>
    simp only [layout] at bad
    split at bad
    · contradiction
    · rename_i large
      exact ⟨_,excessive a b rest parent (Nat.le_of_not_gt large),fun _ _ e => e⟩

end Array

variable {args : List Value}

theorem Installed.array (live : Installed r h .array)
    (parent : Runs (ecmaDispatch caller opts host policy) (inside h r .array)
      (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) (ok : Array.layout args = some (n,vs)) :
    ∃ last cell, Runs (ecmaDispatch caller opts host policy) h
      (construct r.arrayConstructor args (some nt)) last (.ok o) ∧
      last.objects o = some cell ∧ Array.Contents proto n vs cell := by
  obtain ⟨_,_,run,found,contents⟩ := Array.accepted
    (TemplateAudit.ecma _ _ _ _) parent free args ok
  exact ⟨_,_,live.new args run,found,contents⟩

theorem Installed.array_direct (live : Installed r h .array)
    (free : h.objects o = none) (ok : Array.layout args = some (n,vs)) (recv : Value) :
    ∃ last cell, Runs (ecmaDispatch caller opts host policy) h
        (construct r.arrayConstructor args) last (.ok o) ∧
      Runs (ecmaDispatch caller opts host policy) h
        (call (.object r.arrayConstructor) recv args) last (.ok (.object o)) ∧
      last.objects o = some cell ∧ Array.Contents r.arrayProto n vs cell := by
  obtain ⟨last,cell,built,found,contents⟩ := live.array (caller := caller) (opts := opts)
    (host := host) (policy := policy) (live.pushed.lookup Realm.arrayProto) free ok
  exact ⟨_,_,built,(live.array_equivalence recv args).mpr (Runs.bind_normal built .done),found,contents⟩

theorem Installed.array_range (live : Installed r h .array)
    (parent : Runs (ecmaDispatch caller opts host policy) (inside h r .array)
      (getPrototypeFromConstructor r nt Realm.arrayProto) mid (.ok proto))
    (free : mid.objects o = none) (fresh : mid.objects err = none) (diff : err ≠ o)
    (bad : Array.layout args = none) :
    ∃ last, Runs (ecmaDispatch caller opts host policy) h
        (construct r.arrayConstructor args (some nt)) last (.error (.thrown (.object err))) ∧
      last.objects err = some (errorCell (r.errorProto (.native .rangeError))) := by
  obtain ⟨after,run,space⟩ := Array.rejected (TemplateAudit.ecma _ _ _ _) parent free args bad
  have called := withContext_restores _ h _ (context r .array) _ _
    (run.expose_fault r (space err diff fresh))
  exact ⟨_,(live.construct_iff args nt).mpr called,Heap.get_set ..⟩

end Ecma262.Runtime.StandardConstructors
