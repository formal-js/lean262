module

public import Ecma262.Grammar.StringNumeric.DecimalReads

@[expose] public section

namespace Ecma262.Grammar.StringNumeric
open NumericText

/-- The optional ExponentPart retains the signed node's exact unbounded
integer MV. The absent exponent contributes zero. -/
inductive ExponentNodes : List Node → Int → Prop where
  | absent : ExponentNodes [] 0
  | present {ns : List Node} {e : Int} (mv : exponentMV (treeOf .ExponentPart ns) = some e)
      (spell : ExponentText (treeOf .ExponentPart ns).text e)
      (valid : DecimalChars (treeOf .ExponentPart ns).text) :
      ExponentNodes [treeOf .ExponentPart ns] e

theorem ExponentNodes.text (exp : ExponentNodes es e) :
    ExponentText (es.flatMap Node.text) e ∧ DecimalChars (es.flatMap Node.text) := by
  cases exp with
  | absent => exact ⟨.absent,by simp [DecimalChars]⟩
  | present _ spell valid => simpa using And.intro spell valid

theorem indicator_sound (ok : Child .ExponentIndicator node) :
    ∃ c, node.text = [c] ∧ (c = 69 ∨ c = 101) := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change _ ∈ rulesExponentIndicator at m
  simp only [rulesExponentIndicator,List.mem_cons,List.not_mem_nil,or_false] at m
  rw [tree_text]
  rcases m with rfl | rfl
  · exact ⟨101,h.literal,.inr rfl⟩
  · exact ⟨69,h.literal,.inl rfl⟩

theorem exponent_nodes (ob : Observed [expAtom] es) : ∃ e, ExponentNodes es e := by
  rcases ob.opt with absent | present
  · rw [absent.done]
    exact ⟨0,.absent⟩
  · obtain ⟨_,rfl,r,m,_,ns,rfl,h⟩ := present.only no_sep
    change _ ∈ rulesExponentPart at m
    simp only [rulesExponentPart,List.mem_singleton] at m
    subst r
    obtain ⟨i,tail,rfl,ind,t⟩ := h.call no_args
    obtain ⟨s,rfl,hs⟩ := t.only pass_sep
    obtain ⟨c,spell,mark⟩ := indicator_sound ind
    obtain ⟨chars,_,n,mv,scan⟩ := signed_sound hs
    refine ⟨n,.present mv ?_ ?_⟩
    · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,spell]
      exact .present mark scan
    · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,spell]
      exact DecimalChars.append (by simp [DecimalChars]; omega) chars

/-- Four finite mantissa shapes after optional child expansion.
Terminals are retained so that decimalMV executes on the actual parse. -/
inductive Parts : List Node → List Nat → List Nat → Bool → Prop where
  | integer (hw : Child .DecimalDigits w) : Parts [w] w.text [] false
  | trailing (hw : Child .DecimalDigits w) (dot : spelling ts = [46]) :
      Parts [w,.terminal ts] w.text [] true
  | leading (dot : spelling ts = [46]) (hf : Child .DecimalDigits f) :
      Parts [.terminal ts,f] [] f.text true
  | both (hw : Child .DecimalDigits w) (dot : spelling ts = [46]) (hf : Child .DecimalDigits f) :
      Parts [w,.terminal ts,f] w.text f.text true

theorem Parts.spelling_eq (p : Parts ns w f dot) : ns.flatMap Node.text = mantissa w f dot := by
  cases p <;> simp [mantissa, *]

theorem Parts.valid (p : Parts ns w f dot) :
    DecimalMV.Valid w ∧ DecimalMV.Valid f ∧ (dot = false → f = []) ∧ w ++ f ≠ [] := by
  have empty : DecimalMV.Valid [] := by simp [DecimalMV.Valid]
  cases p with
  | integer hw | trailing hw _ =>
    obtain ⟨ne,h,_⟩ := decimal_digits hw
    exact ⟨h,empty,by simp,by simpa using ne⟩
  | leading _ hf =>
    obtain ⟨ne,h,_⟩ := decimal_digits hf
    exact ⟨empty,h,by simp,ne⟩
  | both hw _ hf =>
    obtain ⟨ne,whole,_⟩ := decimal_digits hw
    exact ⟨whole,(decimal_digits hf).2.1,by simp,by simp [ne]⟩

theorem unsigned_shapes (ok : Child .StrUnsignedDecimalLiteral node) :
    (∃ ts, node = treeOf .StrUnsignedDecimalLiteral [.terminal ts] ∧ spelling ts = infinityText) ∨
    ∃ ns es w f dot e, node = treeOf .StrUnsignedDecimalLiteral (ns ++ es) ∧
      Parts ns w f dot ∧ ExponentNodes es e := by
  obtain ⟨r,m,_,ns,rfl,h⟩ := ok
  change _ ∈ rulesStrUnsignedDecimalLiteral at m
  simp only [rulesStrUnsignedDecimalLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · obtain ⟨ts,tail,rfl,spell,t⟩ := h.chars
    rw [t.done]
    exact .inl ⟨ts,rfl,spell⟩
  · obtain ⟨w,tail,rfl,hw,t⟩ := h.call no_sep
    obtain ⟨ts,tail,rfl,spell,t⟩ := t.chars
    rcases t.opt with skip | take
    · obtain ⟨e,he⟩ := exponent_nodes skip
      exact .inr ⟨_,_,_,_,_,_,rfl,.trailing hw spell,he⟩
    · obtain ⟨f,es,rfl,hf,exp⟩ := take.call no_sep
      obtain ⟨e,he⟩ := exponent_nodes exp
      exact .inr ⟨_,_,_,_,_,_,rfl,.both hw spell hf,he⟩
  · obtain ⟨ts,tail,rfl,spell,t⟩ := h.chars
    obtain ⟨f,es,rfl,hf,exp⟩ := t.call no_sep
    obtain ⟨e,he⟩ := exponent_nodes exp
    exact .inr ⟨_,_,_,_,_,_,rfl,.leading spell hf,he⟩
  · obtain ⟨w,es,rfl,hw,exp⟩ := h.call no_sep
    obtain ⟨e,he⟩ := exponent_nodes exp
    exact .inr ⟨_,_,_,_,_,_,rfl,.integer hw,he⟩

theorem Parts.value (choice : Choice) (p : Parts ns w f dot) (exp : ExponentNodes es e) :
    strUnsignedDecimalValue choice (treeOf .StrUnsignedDecimalLiteral (ns ++ es)) =
      some ((decimalParts w f e).round choice) := by
  cases p with
  | @integer w hw | @trailing w _ hw _ =>
    obtain ⟨_,rfl⟩ := hw.form
    have eq := (decimal_digits hw).2.2.2
    cases exp with
    | absent => rw [← eq]; rfl
    | @present expNodes e mv _ _ =>
      rw [← eq]
      simp only [treeOf] at mv
      simp [treeOf,strUnsignedDecimalValue,decimalMV,Node.symbol,Node.children,mv,guard]
  | @leading _ f _ hf =>
    obtain ⟨_,rfl⟩ := hf.form
    have eq := (decimal_digits hf).2.2.2
    cases exp with
    | absent => rw [← eq]; rfl
    | @present expNodes e mv _ _ =>
      rw [← eq]
      simp only [treeOf] at mv
      simp [treeOf,strUnsignedDecimalValue,decimalMV,Node.symbol,Node.children,mv,guard]
  | @both w _ f hw _ hf =>
    obtain ⟨_,rfl⟩ := hw.form
    obtain ⟨_,rfl⟩ := hf.form
    have eq := (decimal_digits hw).2.2.2
    have eq' := (decimal_digits hf).2.2.2
    cases exp with
    | absent => rw [← eq,← eq']; rfl
    | @present expNodes e mv _ _ =>
      rw [← eq,← eq']
      simp only [treeOf] at mv
      simp [treeOf,strUnsignedDecimalValue,decimalMV,Node.symbol,Node.children,mv,guard]

end Ecma262.Grammar.StringNumeric
