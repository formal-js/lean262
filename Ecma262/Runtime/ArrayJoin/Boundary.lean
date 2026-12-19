module

public import Ecma262.Runtime.ArrayJoin.Sized

@[expose] public section

namespace Ecma262.Runtime.ArrayJoin
open ReferenceRecords OperatorsAudit
open TemplateAudit (concatenate joined)
open SubstitutionAudit (str concat_value)

set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {o : ObjectId} {sep initial : JSString}
  {name : Option Key} {args : List Value} {i n : Nat} {h mid final : Heap}
  {v recv : Value} {err : Abrupt}


open StandardObjects (own)
open StandardConstructors.Generic (sized)
open Flatten (Installed publicCall)
variable {base : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
local notation "dispatch" => ecmaDispatch base opts host policy

/-- Fresh allocation preserves the intrinsic method links, including
callability, arity, realm and the alias of values. -/
theorem extend_heap (ins : Installed r h) (fresh : h.objects o = none) (c : Cell) :
    Installed r (h.set o c) := by
  have keep {x : ObjectId} {d : Cell} (see : h.objects x = some d) :
      (h.set o c).objects x = some d := by
    have diff : x ≠ o := by rintro rfl; rw [fresh] at see; contradiction
    simp only [Heap.set,ite_eq_right diff,see]
  obtain ⟨a,existsAt,shape⟩ := ins.array
  have same (k : Key) : own (h.set o c) r.arrayProto k = own h r.arrayProto k := by
    simp only [own,keep existsAt,existsAt]
  refine ⟨⟨a,keep existsAt,shape⟩,?_,by simp only [same]; exact ins.alias⟩
  intro label n code listed
  obtain ⟨fn,link,entry⟩ := ins.methods label n code listed
  obtain ⟨d,atFn,rest⟩ := entry.live
  exact ⟨fn,(same _).trans link,⟨d,keep atFn,rest⟩⟩

/-- A three-hole generic receiver reaches the limit immediately before
its third Get if the separator contains 2^52 code units. Actual public
dispatch has neither a normal nor an abrupt completion there. -/
theorem overflow (ins : Installed r h) (fresh : h.objects o = none)
    (long : sep.val.length = 2^52) :
    ¬ Runs dispatch (h.set o (sized 3 true))
      (publicCall r (lit "join") (.object o) [.string sep]) final out := by
  intro done
  have found : (h.set o (sized 3 true)).objects o = some (sized 3 true) := by simp [Heap.set]
  have less := (public_bound (extend_heap ins fresh _) found (by decide)).mp ⟨_,_,done⟩
  rw [long] at less
  omega

/-- Concrete representable separator. The adjacent smaller case
constructs a valid result under the same public call. -/
theorem boundary (ins : Installed r h) (fresh : h.objects o = none) :
    ∃ big small : JSString, big.val.length = 2^52 ∧ small.val.length = 2^52-1 ∧
      (∀ z res, ¬ Runs dispatch (h.set o (sized 3 true))
        (publicCall r (lit "join") (.object o) [.string big]) z res) ∧
      (∃ text, Runs dispatch (h.set o (sized 3 true))
        (publicCall r (lit "join") (.object o) [.string small])
        (h.set o (sized 3 true)) (.ok (.string text)) ∧ text.val.length = 2^53-2) := by
  have existsString (n : Nat) (bound : n < 2^53) : ∃ s : JSString, s.val.length = n :=
    ⟨⟨List.replicate n 44,by rw [List.length_replicate]; exact bound⟩,List.length_replicate⟩
  obtain ⟨big,long⟩ := existsString (2^52) (by decide)
  obtain ⟨small,short⟩ := existsString (2^52-1) (by decide)
  have found : (h.set o (sized 3 true)).objects o = some (sized 3 true) := by simp [Heap.set]
  have length : (List.replicate (3-1) small.val).flatten.length = 2^53-2 := by
    rw [List.length_flatten,List.map_replicate,List.sum_replicate_nat,short]
  let s : JSString := ⟨_,by rw [length]; decide⟩
  refine ⟨big,small,long,short,fun _ _ => overflow ins fresh long,s,?_,length⟩
  exact (public_sparse_join (extend_heap ins fresh _) found (by decide)).mpr ⟨rfl,s,rfl,rfl⟩

end Ecma262.Runtime.ArrayJoin
