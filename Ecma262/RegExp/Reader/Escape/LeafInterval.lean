module

public import Ecma262.RegExp.Reader.Escape.LeafRanges

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.RegExp.Reader.Leaf
open Grammar PatternGrammar Respell Respell.Mixed UnicodeRewrite
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {nt : NT} {r : Rule} {ρ : Env} {k : Context} {x y root : Node}
    {n : Nat} {ts : Grammar.Stream} {xs : List Node}

theorem interval (a : Scalar x) (b : Scalar y) (ok : orderedEndpoints x y = true)
    (annex : Bool) (left right : CharSet (mode k)) :
    (compileRange (mode k) annex x y left right).isSome = true := by
  obtain ⟨⟨p,px⟩,no⟩ := a
  obtain ⟨⟨q,qy⟩,no'⟩ := b
  have small (p : CodePoint) :
      p.val < (if mode k == .bmp then 65536 else 1114112) := by
    unfold mode
    split <;> exact p.isLt
  have le : p.val ≤ q.val := by simpa [orderedEndpoints,px,qy] using ok
  simp only [compileRange,no,no',Bool.or_self,Bool.false_eq_true,↓reduceIte,
    classCharacter,px,qy,Option.bind_eq_bind,Option.bind_some,Mode.ofValue,dite_eq_left (small _)]
  simp [guard,le]

theorem ordered_range (a : UnitClass k x) (b : UnitClass k y) (u : ρ .UnicodeMode = true)
    (ok : validClassRange k.annex (ρ .UnicodeMode) x y = true)
    (left right : CharSet (mode k)) :
    (compileRange (mode k) k.annex x y left right).isSome = true := by
  unfold validClassRange at ok
  rw [u] at ok
  split at ok
  · simp at ok
  rename_i no
  obtain ⟨a',b'⟩ : isCharacterClass x = false ∧ isCharacterClass y = false := by simpa using no
  exact interval ⟨a.2 a',a'⟩ ⟨b.2 b',b'⟩ ok _ _ _

private theorem range_cons {a b c d : Node} (tag : nt = .NonemptyClassRanges ∨ nt = .NonemptyClassRangesNoDash)
    (u : ρ .UnicodeMode = true) (ha : UnitClass k a) (hc : UnitClass k c) (hd : Total k d)
    (ok : validClassRange k.annex (ρ .UnicodeMode) a c = true) :
    Total k (.production nt ts ρ [a,b,c,d]) := by
  intro ic
  have go : ((compileToCharSet (mode k) ic a k.annex).bind fun left =>
      (compileToCharSet (mode k) ic c k.annex).bind fun right =>
      (compileRange (mode k) k.annex a c left right).bind fun range =>
      (compileToCharSet (mode k) ic d k.annex).bind fun tail => some (range.union tail)).isSome = true :=
    Leaf.bind (ha.1 ic) fun _ => Leaf.bind (hc.1 ic) fun _ =>
      Leaf.bind (ordered_range ha hc u ok _ _) fun _ => Leaf.bind (hd ic) fun _ => rfl
  rcases tag with rfl|rfl <;> exact go

theorem range_result (tag : nt = .NonemptyClassRanges ∨ nt = .NonemptyClassRangesNoDash)
    (mem : r ∈ productions {} nt) (u : ρ .UnicodeMode = true)
    (ok : validPatternNode k.annex k.sets root n (.production nt ts ρ xs) = true)
    (cs : Parts k r.rhs xs) :
    Total k (.production nt ts ρ xs) := by
  rcases tag with rfl|rfl
  all_goals
    first | change _ ∈ rulesNonemptyClassRanges at mem | change _ ∈ rulesNonemptyClassRangesNoDash at mem
  all_goals
    simp only [rulesNonemptyClassRanges,rulesNonemptyClassRangesNoDash,List.mem_cons,List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl|rfl|rfl
  all_goals
    cases cs with
    | call a tail =>
      first
      | (cases tail with | nil => exact a.1)
      | (cases tail with | call b last =>
           cases last
           intro ic
           unfold compileToCharSet compileToCharSetWith; rw [folded]
           dsimp only [Node.symbol,Node.children,List.map_cons,List.map_nil,Option.bind_eq_bind]
           exact Leaf.bind (a.1 ic) fun _ => Leaf.bind (b ic) fun _ => rfl)
      | (cases tail with | chars tail =>
           cases tail with | call c tail =>
             cases tail with | call d last =>
               cases last
               exact range_cons (by first | exact .inl rfl | exact .inr rfl) u a c d ok)

end Ecma262.RegExp.Reader.Leaf
