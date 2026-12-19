module

public import Ecma262.Runtime.SubstitutionAudit.Positions

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.StringAudit
open StringFn SubstitutionAudit
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

/-- A direct presentation of the nonempty-separator loop. First enforces
minimality of each match, and the terminal rule excludes all subsequent
matches. The trailing component is retained even when empty. -/
inductive Parts (s sep : JSString) : Nat → List JSString → Prop
  | last (absent : ∀ j, cursor ≤ j → ¬Occurs s sep j) :
      Parts s sep cursor [interval s cursor s.val.length]
  | cut (here : First s sep cursor i) (tail : Parts s sep (i+sep.val.length) more) :
      Parts s sep cursor (interval s cursor i :: more)

def pieces (s sep : JSString) : Nat → List Nat → List JSString
  | a, [] => [interval s a s.val.length]
  | a, i :: is => interval s a i :: pieces s sep (i+sep.val.length) is

variable {s sep : JSString} {cursor i n : Nat} {xs : List JSString} {hits : List Nat}

theorem parts_iff (nonempty : sep.val ≠ []) :
    Parts s sep cursor xs ↔ pieces s sep cursor (matchPositions s sep cursor) = xs := by
  have step : max 1 sep.val.length = sep.val.length :=
    Nat.max_eq_right (List.length_pos_iff.mpr nonempty)
  constructor
  · intro p
    induction p with
    | last no => rw [matchPositions,absent.mpr no]; rfl
    | cut found _ ih => rw [matchPositions,first.mpr found,step,pieces,ih]
  · rintro rfl
    have ok := positions s sep cursor
    generalize matchPositions s sep cursor = ms at ok ⊢
    induction ok with
    | stop last => exact .last last
    | next here _ ih => rw [step] at ih; exact .cut here ih

def rejoin (sep : JSString) : List JSString → Units
  | [] => []
  | part :: rest => part.val ++ rest.flatMap (fun next => sep.val ++ next.val)

theorem Parts.nonempty (p : Parts s sep cursor xs) : xs ≠ [] := by
  cases p <;> simp

theorem Parts.reassemble (p : Parts s sep cursor xs) :
    rejoin sep xs = s.val.drop cursor := by
  induction p with
  | last no =>
    simp [rejoin,interval]
    exact List.take_of_length_le (by simp)
  | @cut a i more here tail ih =>
    have step : rejoin sep (interval s a i :: more) =
        (interval s a i).val ++ (sep.val ++ rejoin sep more) := by
      have := tail.nonempty
      cases more with
      | nil => contradiction
      | cons => simp [rejoin,List.append_assoc]
    rw [step,ih]
    obtain ⟨low,⟨_,text⟩,_⟩ := here
    have rhs := List.take_append_drop sep.val.length (s.val.drop i)
    rw [text,List.drop_drop] at rhs
    rw [rhs]
    have lhs := List.take_append_drop (i-a) (s.val.drop a)
    rw [List.drop_drop,Nat.add_sub_of_le low] at lhs
    exact lhs

private abbrev Buffer := Option (List JSString) × Nat × List JSString

private def splitStep (s sep : JSString) (limit i : Nat) (state : Buffer) : Id (ForInStep Buffer) :=
  let a := state.2.1
  let rev := interval s a i :: state.2.2
  if rev.length = limit then pure (.done (some rev.reverse,a,rev))
  else pure (.yield (none,i+sep.val.length,rev))

private def finish (s : JSString) (state : Buffer) :=
  match state.1 with
  | some result => result
  | none => (interval s state.2.1 s.val.length :: state.2.2).reverse

private theorem loop (s sep : JSString) (limit : Nat) (hits : List Nat)
    (a : Nat) (rev : List JSString) (room : rev.length < limit) :
    finish s (forIn (m := Id) hits (none,a,rev) (splitStep s sep limit)) =
      rev.reverse ++ (pieces s sep a hits).take (limit - rev.length) := by
  induction hits generalizing a rev with
  | nil =>
    rw [List.forIn_nil,pieces,List.take_of_length_le (by simp; omega)]
    exact List.reverse_cons
  | cons i is ih =>
    let part := interval s a i
    rw [List.forIn_cons,pieces]
    by_cases last : (part :: rev).length = limit
    · have one : limit - rev.length = 1 := by simp at last; omega
      simp only [splitStep,part] at last ⊢
      rw [ite_eq_left last,one]
      exact List.reverse_cons
    · have left : (part :: rev).length < limit := by simp at last ⊢; omega
      have next := ih (i+sep.val.length) (part::rev) left
      have succ : limit - rev.length = limit - (part::rev).length + 1 := by simp; omega
      unfold splitStep
      rw [ite_eq_right last,succ,List.take_succ_cons]
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at next
      exact next

/-- The runtime implementation iterates over a pure list of positions.
Its early return agrees with taking a prefix of the spec's list for every
limit, including a limit that falls on the last separator. -/
theorem split_nonempty (s sep : JSString) (nonempty : sep.val ≠ []) (limit : Nat) :
    splitText s sep limit = (pieces s sep 0 (matchPositions s sep 0)).take limit := by
  by_cases zero : limit = 0
  · subst limit; rfl
  unfold splitText
  rw [ite_eq_right zero,ite_eq_right (by simpa)]
  by_cases blank : s.val = []
  · have miss : JSString.indexOf s sep 0 = none := by
      apply absent.mpr
      intro j _ hit
      have := hit.1
      rw [blank,List.length_nil] at this
      have := List.length_pos_iff.mpr nonempty
      omega
    rw [ite_eq_left (by simpa),matchPositions,miss,pieces,List.take_of_length_le (by simp; omega)]
    have eq : interval s 0 s.val.length = s := Subtype.ext (by simp [interval])
    rw [eq]; rfl
  rw [ite_eq_right (by simpa)]
  have done := loop s sep limit (matchPositions s sep 0) 0 [] (by simp; omega)
  simp only [finish,Id.run,pure,Bind.bind,List.reverse_nil,List.length_nil,List.nil_append,Nat.sub_zero] at done ⊢
  split at done <;> rename_i same <;> erw [same] <;> exact done

theorem split_empty (s : JSString) (limit : Nat) :
    splitText s JSString.empty limit = (s.val.take limit).map StringFn.singleton := by
  cases limit <;> rfl

theorem split_bound (s sep : JSString) (limit : Nat) :
    (splitText s sep limit).length ≤ limit := by
  by_cases empty : sep.val = []
  · have eq : sep = JSString.empty := Subtype.ext empty
    rw [eq,split_empty,List.length_map,List.length_take]
    exact Nat.min_le_left _ _
  · rw [split_nonempty _ _ empty,List.length_take]
    exact Nat.min_le_left _ _

end Ecma262.Runtime.StringAudit
