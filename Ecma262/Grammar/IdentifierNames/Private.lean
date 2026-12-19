module

public import Ecma262.Grammar.IdentifierNames.Equality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.IdentifierNames

private theorem private_value (span hash : Stream) (env : Env) (n : Node) :
    identifierCodePoints (.production .PrivateIdentifier span env [.terminal hash,n]) =
      (identifierCodePoints n).map (35 :: ·) := by
  change (do return 35 :: (← [some [],identifierCodePoints n].mapM id).flatten : Option Source) = _
  cases identifierCodePoints n <;> simp

/-- Isolate the exact embedded name. The number sign is a literal
source character and the prefix of the resulting StringValue. -/
theorem private_name {c : Config} {xs : Source}
    (d : Parse c .PrivateIdentifier [] (input xs)) :
    ∃ (ys : Source) (p : Parse c .IdentifierName [] (input ys)),
      xs = 35 :: ys ∧ identifierCodePoints (root d) = (identifierCodePoints (root p)).map (35 :: ·) := by
  generalize eq : input xs = ts at d
  cases d with
  | @call _ r _ _ portion _ _ _ row _ sub _ done =>
    cases done
    change r ∈ rulesPrivateIdentifier at row
    obtain rfl := List.mem_singleton.mp row
    change ∃ (ys : Source) (p : Parse c .IdentifierName [] (input ys)),
      xs = 35 :: ys ∧ identifierCodePoints
        (.production .PrivateIdentifier (portion ++ []) (fun _ => false) sub.forest) =
        (identifierCodePoints (root p)).map (35 :: ·)
    generalize h : portion ++ ([] : Stream) = raw at sub
    cases sub with
    | @chars _ _ _ rest _ chars tok name =>
      have spelling : chars = [35] := by
        rcases chars with _|⟨p,_|⟨q,tail⟩⟩
        · simp at tok
        · exact congrArg (· :: []) (Fin.ext (List.cons.inj tok).1)
        · simp at tok
      subst chars
      rw [h] at eq
      obtain ⟨_,ys,split,left,right⟩ := List.map_eq_append_iff.mp eq
      rw [Notation.input_inj left] at split
      subst rest
      refine ⟨ys,name,split,?_⟩
      have forest {ts : Stream} (p : Parse c .IdentifierName [] ts) : p.forest = [root p] := by
        cases p with
        | call _ _ _ _ last => cases last; simp only [root,Derivation.forest,List.append_nil]
      erw [Derivation.forest,forest name,private_value]
      rfl

theorem private_string {c : Config} {xs : Source}
    (d : Parse c .PrivateIdentifier [] (input xs)) :
    ∃ (ys : Source) (p : Parse c .IdentifierName [] (input ys)),
      xs = 35 :: ys ∧ ∀ s, identifierStringValue (root d) = some s ↔
        ∃ name, identifierStringValue (root p) = some name ∧ s.val = 35 :: name.val := by
  obtain ⟨ys,p,shape,ok⟩ := private_name d
  refine ⟨ys,p,shape,?_⟩
  intro s
  cases val : identifierCodePoints (root p) with
  | none => simp [identifierStringValue,ok,val]
  | some ps =>
    rw [val] at ok
    change identifierCodePoints (root d) = some (35 :: ps) at ok
    rw [string_iff ok]
    change s.val = 35 :: ps.flatMap UTF16.encode ↔ _
    constructor
    · intro eq
      have bound := s.property
      rw [eq,List.length_cons] at bound
      exact ⟨⟨_,Nat.lt_of_succ_lt bound⟩,(string_iff val).mpr rfl,eq⟩
    · rintro ⟨name,h,eq⟩
      rw [eq,(string_iff val).mp h]

end Ecma262.Grammar.IdentifierNames
