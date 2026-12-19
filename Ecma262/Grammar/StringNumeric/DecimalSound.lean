module

public import Ecma262.Grammar.StringNumeric.DecimalTree

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

theorem rounded_not_nan (neg : Bool) (n d : Nat) (h : d > 0) :
    Number.roundTicks neg n d h ≠ .nan := by
  unfold Number.roundTicks
  dsimp only
  split <;> simp

theorem Parts.head (p : Parts ns w f dot) :
    ∃ c cs, mantissa w f dot = c::cs ∧ 46 ≤ c ∧ c ≤ 57 := by
  obtain ⟨whole,fraction,nodot,ne⟩ := p.valid
  cases w with
  | nil =>
    cases dot with
    | false => simp [nodot rfl] at ne
    | true => exact ⟨46,f,rfl,by decide,by decide⟩
  | cons c cs =>
    have valid := whole c (by simp)
    cases dot
    · exact ⟨c,cs,rfl,by omega,by omega⟩
    · exact ⟨c,cs ++ 46::f,rfl,by omega,by omega⟩

theorem Parts.chars (p : Parts ns w f dot) : DecimalChars (mantissa w f dot) := by
  obtain ⟨whole,fraction,_⟩ := p.valid
  have alphabet {xs} (valid : DecimalMV.Valid xs) : DecimalChars xs := by
    intro c hc
    have := valid c hc
    omega
  cases dot
  · exact alphabet whole
  · exact (alphabet whole).append (DecimalChars.append (xs:=[46]) (by simp [DecimalChars])
      (alphabet fraction))

structure UnsignedResult (choice : Choice) (xs : List Nat) (n : Number) : Prop where
  plain : Plain xs
  nonempty : xs ≠ []
  signless : sign xs = (false,xs)
  noBase : nonDecimal xs = none
  numeric : n ≠ .nan
  signed : ∀ ys neg, sign ys = (neg,xs) →
    decimalNumber choice ys = some (if neg then n.unaryMinus else n)

theorem infinity_result (choice : Choice) : UnsignedResult choice infinityText (.inf false) := by
  refine ⟨by simp [Plain,infinityText],by simp [infinityText],rfl,rfl,by simp,?_⟩
  intro ys neg signEq
  unfold decimalNumber
  rw [signEq]
  cases neg <;> rfl

theorem finite_result (choice : Choice) (p : Parts ns w f dot) (exp : ExponentNodes es e) :
    UnsignedResult choice ((ns ++ es).flatMap Node.text) ((decimalParts w f e).round choice) := by
  rw [List.flatMap_append,p.spelling_eq]
  obtain ⟨whole,fraction,nodot,ne⟩ := p.valid
  obtain ⟨spell,chars⟩ := exp.text
  obtain ⟨c,cs,head,lo,hi⟩ := p.head
  have alphabet := p.chars.append chars
  refine ⟨alphabet.plain,by simp [head],?_,alphabet.no_base,?_,?_⟩
  · rw [head,List.cons_append]
    unfold sign
    split <;> first | rfl | (simp_all only [List.cons.injEq]; omega)
  · have valid : DecimalMV.Valid (decimalParts w f e).digits :=
      fun c h => (List.mem_append.mp h).elim (whole c) (fraction c)
    rw [DecimalMV.round_eq _ _ valid]
    exact rounded_not_nan _ _ _ _
  · exact fun _ _ h => decimal_scanner choice whole fraction nodot ne spell h

theorem unsigned_sound (choice : Choice) (ok : Child .StrUnsignedDecimalLiteral node) :
    ∃ n, strUnsignedDecimalValue choice node = some n ∧ UnsignedResult choice node.text n := by
  rcases unsigned_shapes ok with ⟨ts,rfl,spell⟩ | ⟨ns,es,w,f,dot,e,rfl,p,exp⟩
  · refine ⟨.inf false,rfl,?_⟩
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,spell]
    exact infinity_result choice
  · rw [tree_text]
    exact ⟨_,p.value choice exp,finite_result choice p exp⟩

theorem non_nan_minus (h : n ≠ Number.nan) : n.unaryMinus ≠ .nan := by
  cases n <;> simp_all [Number.unaryMinus]

theorem decimal_sound (choice : Choice) (ok : Child .StrDecimalLiteral node) :
    Plain node.text ∧ node.text ≠ [] ∧ nonDecimal node.text = none ∧
      ∃ n, strDecimalValue choice node = some n ∧ decimalNumber choice node.text = some n ∧
        n ≠ .nan := by
  obtain ⟨d,hd,shape⟩ := signed_child (inner:=.StrUnsignedDecimalLiteral) ok no_args rfl
  obtain ⟨n,mv,h⟩ := unsigned_sound choice hd
  rcases shape with rfl | ⟨ts,rfl,spell | spell⟩
  · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨h.plain,h.nonempty,h.noBase,n,mv,h.signed _ false h.signless,h.numeric⟩
  · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,spell]
    exact ⟨Plain.append (by simp [Plain]) h.plain,by simp,rfl,n,
      by simp [treeOf,strDecimalValue,mv,spell],h.signed _ false rfl,h.numeric⟩
  · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,spell]
    exact ⟨Plain.append (by simp [Plain]) h.plain,by simp,rfl,n.unaryMinus,
      by simp [treeOf,strDecimalValue,mv,spell],h.signed _ true rfl,non_nan_minus h.numeric⟩

end Ecma262.Grammar.StringNumeric
