module

public import Ecma262.Runtime.ArrayFolds.Seeding

@[expose] public section

namespace Ecma262.Runtime.ArrayFolds
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {h f : Heap} {δ : Dispatch} {r : Realm} {args : List Value} {d ix : Bool}
  {recv v : Value}

/-- The reduction callback indices form exactly the sequence of present
indices, with the first omitted iff no seed argument was provided. The
sublist proof is relative to the initial length, despite live HasProperty,
Get and callback effects throughout the traversal. -/
theorem reduction_order
    (ok : Runs δ h (arrayMethod r (Operation.reduce d).code recv args) f (.ok v)) :
    ∃ o n start cb c seen called,
      ArrayPublic.receiver δ r recv h start (.ok (o,n)) ∧ n < 2^53 ∧
      argument args 0 = .object cb ∧ start.objects cb = some c ∧ c.callable = true ∧
      History δ o (.object cb) (indices d n) args[1]? start (some v) f seen called ∧
      seen.Sublist (indices d n) ∧ called.Nodup ∧
      called = (if args[1]?.isSome then seen else seen.drop 1) ∧
      (args[1]? = none → seen ≠ []) := by
  change run δ _ _ _ _ at ok
  rw [algorithm,success_iff] at ok
  obtain ⟨o,n,start,cb,c,got,safe,arg,live,callable,ran⟩ := ok
  rw [body,arg] at ran
  obtain ⟨seen,called,log⟩ := reduce_ok.mp ran
  obtain ⟨sub,eq,empty⟩ := log.order
  refine ⟨_,_,_,_,_,_,_,got,safe,arg,live,callable,log,sub,?_,eq,?_⟩
  · have unique := (once d n).sublist sub
    rw [eq]
    split
    · exact unique
    · exact unique.sublist (List.drop_sublist _ _)
  · exact fun noSeed noPresent => by cases empty.mpr ⟨noSeed,noPresent⟩

/-- Both projections of the FindViaPredicate record share the identical
search, including the last receiver state and the value held during Call. -/
theorem find_result :
    Runs δ h (arrayMethod r (Operation.find d ix).code recv args) f (.ok v) ↔
    ∃ o n start cb c record,
      ArrayPublic.receiver δ r recv h start (.ok (o,n)) ∧ n < 2^53 ∧
      argument args 0 = .object cb ∧ start.objects cb = some c ∧ c.callable = true ∧
      search δ r o (.object cb) (argument args 1) (indices d n) start f (.ok record) ∧
      v = select ix record := by
  change run δ _ _ _ _ ↔ _
  rw [algorithm,success_iff]
  constructor
  · rintro ⟨o,n,start,cb,c,got,safe,arg,live,callable,ran⟩
    rw [body,arg,followed_ok] at ran
    obtain ⟨_,record,log,rfl,eq⟩ := ran
    exact ⟨_,_,_,_,_,_,got,safe,arg,live,callable,log,Except.ok.inj eq⟩
  · rintro ⟨o,n,start,cb,c,record,got,safe,arg,live,callable,log,rfl⟩
    refine ⟨_,_,_,_,_,got,safe,arg,live,callable,?_⟩
    rw [body,arg,followed_ok]
    exact ⟨_,_,log,rfl,rfl⟩

end Ecma262.Runtime.ArrayFolds
