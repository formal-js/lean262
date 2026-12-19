module

public import Ecma262.Grammar.StringNumeric.SignedInteger

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

inductive PrefixGrammar : NT → Base → Nat → Nat → Prop where
  | binary : PrefixGrammar .BinaryIntegerLiteral .binary 98 66
  | octal : PrefixGrammar .OctalIntegerLiteral .octal 111 79
  | hex : PrefixGrammar .HexIntegerLiteral .hex 120 88

theorem PrefixGrammar.rules (g : PrefixGrammar nt b l u) : productions {} nt =
    [⟨[],[.chars [48,l], .call b.digits [.pass .Sep]],.always⟩,
     ⟨[],[.chars [48,u], .call b.digits [.pass .Sep]],.always⟩] := by
  cases g <;> rfl

theorem PrefixGrammar.inner (g : PrefixGrammar nt b l u) :
    Rule.mk [] [.call nt [.pass .Sep]] .always ∈ productions {} .NonDecimalIntegerLiteral := by
  change _ ∈ rulesNonDecimalIntegerLiteral
  cases g <;> simp [rulesNonDecimalIntegerLiteral]

theorem PrefixGrammar.marker (g : PrefixGrammar nt b l u) (mark : c = l ∨ c = u) :
    Plain [48,c] ∧ ∀ xs, nonDecimal (48::c::xs) = readDigits b.radix xs := by
  cases g <;> rcases mark with rfl | rfl <;> exact ⟨by simp [Plain],fun _ => rfl⟩

theorem PrefixGrammar.sound (g : PrefixGrammar nt b l u) (ok : Child nt node) :
    Plain node.text ∧ ∃ n, nonDecimal node.text = some n := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  rw [g.rules] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [tree_text]
  have aux (c : Nat) (mark : c = l ∨ c = u)
      (ob : Observed [.chars [48,c],.call b.digits [.pass .Sep]] ns) :
      Plain (ns.flatMap Node.text) ∧ ∃ n, nonDecimal (ns.flatMap Node.text) = some n := by
    obtain ⟨ts,tail,rfl,head,t⟩ := ob.chars
    obtain ⟨d,rfl,hd⟩ := t.only pass_sep
    obtain ⟨p,scan⟩ := g.marker mark
    obtain ⟨ne,valid⟩ := digits_sound b d hd
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,head]
    refine ⟨p.append (b.plain valid),?_⟩
    simp only [List.cons_append,List.nil_append,scan]
    exact (read_iff _ _).mpr ⟨ne,valid⟩
  rcases m with rfl | rfl
  · exact aux l (.inl rfl) h
  · exact aux u (.inr rfl) h

theorem nondecimal_sound (ok : Child .NonDecimalIntegerLiteral node) :
    Plain node.text ∧ ∃ n, nonDecimalMV node = some n ∧ nonDecimal node.text = some n := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change _ ∈ rulesNonDecimalIntegerLiteral at m
  simp only [rulesNonDecimalIntegerLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  have aux {nt b l u} (g : PrefixGrammar nt b l u) (ob : Observed [.call nt [.pass .Sep]] ns) :
      Plain (treeOf .NonDecimalIntegerLiteral ns).text ∧
      ∃ n, nonDecimalMV (treeOf .NonDecimalIntegerLiteral ns) = some n ∧
        nonDecimal (treeOf .NonDecimalIntegerLiteral ns).text = some n := by
    obtain ⟨d,rfl,hd⟩ := ob.only pass_sep
    obtain ⟨p,n,t⟩ := g.sound hd
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨p,n,by change nonDecimal d.digits = some n; rwa [p.digits],t⟩
  rcases m with rfl | rfl | rfl
  · exact aux .binary h
  · exact aux .octal h
  · exact aux .hex h

theorem PrefixGrammar.scan (g : PrefixGrammar nt b l u) (mark : c = l ∨ c = u)
    (ok : readDigits b.radix xs = some n) :
    Plain (48::c::xs) ∧ Reads .NonDecimalIntegerLiteral (48::c::xs) := by
  obtain ⟨p,reads⟩ := scan_digits b ok
  have first := (g.marker mark).1
  refine ⟨first.append p,Reads.always g.inner (Reads.asArg ?_ pass_sep)⟩
  refine Reads.always (rhs := [.chars [48,c],.call b.digits [.pass .Sep]]) ?_ ?_
  · rw [g.rules]
    rcases mark with rfl | rfl
    · exact .head _
    · exact .tail _ (.head _)
  · exact Accepts.chars [48,c] (fun d h => Nat.lt_of_le_of_lt (first d h).2.1 (by decide))
      (reads.asArg pass_sep)

theorem nondecimal_scan (ok : nonDecimal xs = some n) :
    Plain xs ∧ Reads .NonDecimalIntegerLiteral xs := by
  unfold nonDecimal at ok
  split at ok
  · split at ok
    · rename_i h
      exact PrefixGrammar.hex.scan h.symm ok
    · split at ok
      · rename_i h
        exact PrefixGrammar.binary.scan h.symm ok
      · split at ok
        · rename_i h
          exact PrefixGrammar.octal.scan h.symm ok
        · contradiction
  · contradiction

end Ecma262.Grammar.StringNumeric
