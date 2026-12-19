module

public import Ecma262.Grammar.StringNumeric.Grammar

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

def Plain (xs : List Nat) := ∀ d ∈ xs, 40 ≤ d ∧ d ≤ 122 ∧ d ≠ 95

theorem Plain.append (first : Plain xs) (second : Plain ys) : Plain (xs ++ ys) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (first d) (second d)

theorem Plain.digits {node : Node} (h : Plain node.text) : node.digits = node.text := by
  apply List.filter_eq_self.mpr
  intro c hc
  simp [(h c hc).2.2]

theorem Plain.clean (h : Plain xs) (c : Nat) (hc : c ∈ xs) : white c = false := by
  have := h c hc
  simp [white]
  omega

inductive Base where
  | binary | octal | dec | hex

def Base.radix : Base → Radix
  | .binary => ⟨2,by decide⟩
  | .octal => ⟨8,by decide⟩
  | .dec => decimal
  | .hex => ⟨16,by decide⟩

def Base.digit : Base → NT
  | .binary => .BinaryDigit
  | .octal => .OctalDigit
  | .dec => .DecimalDigit
  | .hex => .HexDigit

def Base.digits : Base → NT
  | .binary => .BinaryDigits
  | .octal => .OctalDigits
  | .dec => .DecimalDigits
  | .hex => .HexDigits

def Base.codes : Base → List Nat
  | .binary => [48,49]
  | .octal => [48,49,50,51,52,53,54,55]
  | .dec => [48,49,50,51,52,53,54,55,56,57]
  | .hex => [48,49,50,51,52,53,54,55,56,57,97,98,99,100,101,102,65,66,67,68,69,70]

def charRule (c : Nat) : Rule := ⟨[],[.chars [c]],.always⟩

theorem Base.digit_rules (b : Base) : productions {} b.digit = b.codes.map charRule := by
  cases b <;> rfl

theorem Base.digits_rules (b : Base) : productions {} b.digits = [
    ⟨[],[.call b.digit []],.always⟩,
    ⟨[],[.call b.digits [.pass .Sep],.call b.digit []],.always⟩,
    ⟨[(.Sep,true)],[.call b.digits [.on .Sep],.call .NumericLiteralSeparator [],
      .call b.digit []],.always⟩] := by
  cases b <;> rfl

theorem Base.mem_codes (b : Base) (c : Nat) : c ∈ b.codes ↔ digitValue c < b.radix.val := by
  cases b <;> simp [codes,radix,decimal,digitValue] <;> split <;>
    first | omega | split <;> first | omega | split <;> omega

theorem Base.plain (b : Base) (h : ∀ d ∈ xs, digitValue d < b.radix.val) : Plain xs := by
  intro d hd
  have ok := h d hd
  have bound : b.radix.val ≤ 16 := by cases b <;> decide
  unfold digitValue at ok
  repeat first | omega | split at ok

theorem Observed.literal (ob : Observed [.chars codes] nodes) :
    nodes.flatMap Node.text = codes := by
  obtain ⟨ts,tail,rfl,h,t⟩ := ob.chars
  rw [t.done]
  simpa [Node.text,Node.span]

theorem digit_sound (b : Base) (ok : Child b.digit node) :
    ∃ c, node.text = [c] ∧ digitValue c < b.radix.val := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  rw [b.digit_rules] at m
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  exact ⟨c,(tree_text _ _).trans h.literal,(b.mem_codes c).mp hc⟩

theorem digit_reads (b : Base) (lt : digitValue c < b.radix.val) : Reads b.digit [c] := by
  have bound := b.plain (xs := [c]) (by simpa using lt)
  refine Reads.always (rhs := [.chars [c]]) ?_ ?_
  · rw [b.digit_rules]
    exact List.mem_map.mpr ⟨c,(b.mem_codes c).mpr lt,rfl⟩
  · exact Accepts.chars [c] (fun d hd => Nat.lt_of_le_of_lt (bound d hd).2.1 (by decide)) .done

theorem digits_sound (b : Base) (node : Node) (ok : Child b.digits node) :
    node.text ≠ [] ∧ ∀ d ∈ node.text, digitValue d < b.radix.val := by
  obtain ⟨r,m,a,ns,rfl,h⟩ := ok
  rw [b.digits_rules] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rw [tree_text]
  rcases m with rfl | rfl | rfl
  · obtain ⟨d,rfl,hd⟩ := h.only no_args
    obtain ⟨c,hc,lt⟩ := digit_sound b hd
    simp [hc,lt]
  · obtain ⟨prev,tail,rfl,hp,t⟩ := h.call pass_sep
    obtain ⟨d,rfl,hd⟩ := t.only no_args
    obtain ⟨c,hc,lt⟩ := digit_sound b hd
    obtain ⟨_,valid⟩ := digits_sound b prev hp
    simp [hc]
    intro x hx
    rcases hx with hx | rfl
    · exact valid x hx
    · exact lt
  · exact False.elim (Bool.false_ne_true (a .Sep true (by simp)))
termination_by sizeOf node
decreasing_by subst_vars; simp [treeOf]; omega

theorem digits_reads (b : Base) (ne : xs ≠ [])
    (valid : ∀ d ∈ xs, digitValue d < b.radix.val) : Reads b.digits xs := by
  rw [← List.reverse_reverse xs] at ne valid ⊢
  generalize xs.reverse = ys at *
  induction ys with
  | nil => contradiction
  | cons c ys ih =>
    rw [List.reverse_cons] at ne valid ⊢
    generalize ys.reverse = xs at *
    have single := digit_reads b (valid c (by simp))
    by_cases e : xs = []
    · subst xs
      exact Reads.always (by rw [b.digits_rules]; exact .head _) (single.asArg no_args)
    · have earlier := ih e (fun d hd => valid d (by simp [hd]))
      exact Reads.always (by rw [b.digits_rules]; exact .tail _ (.head _))
        (earlier.cons pass_sep (single.asArg no_args))

end Ecma262.Grammar.StringNumeric
