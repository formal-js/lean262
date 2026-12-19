module

public import Ecma262.StringNumericAudit.Values

@[expose] public section

namespace Ecma262.StringNumericAudit
open Grammar Grammar.StringNumeric NumericText

variable {n : Choice → Number} {z : Option Int} {s : JSString} {k : StringNumeric.Kind} {node : Node}

theorem unsigned (h : Child .StrUnsignedDecimalLiteral node) (a : Sign) :
    ∃ n z, Middle (a.write node.text) n z := by
  rcases unsigned_shapes h with ⟨ts,rfl,spell⟩ | ⟨ns,es,w,f,dot,e,rfl,p,ex⟩
  · simp only [tree_text,List.flatMap_cons,terminal_text,spell,List.flatMap_nil,List.append_nil]
    exact ⟨_,_,.infinity a⟩
  · rw [tree_text,List.flatMap_append,p.spelling_eq]
    obtain ⟨whole,fraction,nodot,nonempty⟩ := p.valid
    exact ⟨_,_,.decimal a ⟨whole,fraction,nodot,nonempty⟩ (of_exponent ex.text.1)⟩

theorem numeric (h : Child .StrNumericLiteral node) : ∃ n z, Middle node.text n z := by
  obtain ⟨r,m,_,ns,rfl,seen⟩ := h
  change r ∈ rulesStrNumericLiteral at m
  simp only [rulesStrNumericLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨_,rfl,h⟩ := seen.only no_args
    obtain ⟨_,u,case⟩ := signed_child (inner := .StrUnsignedDecimalLiteral) h no_args rfl
    rcases case with rfl|⟨ts,rfl,spell|spell⟩
    · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact unsigned u .absent
    · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,spell]
      exact unsigned u .plus
    · simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil,terminal_text,spell]
      exact unsigned u .minus
  · obtain ⟨_,rfl,h⟩ := seen.only no_sep
    obtain ⟨_,_,_,scan⟩ := nondecimal_sound h
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨_,_,.radix (of_radix scan)⟩

theorem integer (h : Child .StrIntegerLiteral node) :
    ∃ n i, Middle node.text n (some i) := by
  obtain ⟨r,m,_,ns,rfl,seen⟩ := h
  change r ∈ rulesStrIntegerLiteral at m
  simp only [rulesStrIntegerLiteral,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · obtain ⟨_,rfl,h⟩ := seen.only no_sep
    obtain ⟨_,_,_,_,scan⟩ := signed_sound h
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    generalize word : Node.text _ = ds at scan ⊢
    cases of_signed scan with
    | @digits ds a valid ne =>
      have m : Mantissa ds [] false := ⟨valid,by simp [DecimalMV.Valid],fun _ => rfl,
        by simpa using ne⟩
      have value := Middle.decimal a m .absent
      rw [List.append_nil] at value
      exact ⟨_,_,value⟩
  · obtain ⟨_,rfl,h⟩ := seen.only no_sep
    obtain ⟨_,_,_,scan⟩ := nondecimal_sound h
    simp only [tree_text,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨_,_,.radix (of_radix scan)⟩

/-- Preserve the actual generated root and padding children, the exact
middle nonterminal, and the two interpretations of its character span. -/
inductive Trace (k : StringNumeric.Kind) : Node → (Choice → Number) → Option Int → Prop where
  | empty (pad : Pad ns) : Trace k (treeOf k.goal ns) (fun _ => .zero) (some 0)
  | padded {n : Choice → Number} {z : Option Int} (left : Pad l) (child : Child k.middle x) (right : Pad r)
      (form : Middle x.text n z) (requiresInt : k = .bigint → z ≠ none) :
      Trace k (treeOf k.goal (l ++ x :: r)) n z

theorem trace (p : RuntimeParse k.goal s) : ∃ n z, Trace k (root p) n z := by
  obtain ⟨⟨r,m,_,ns,eq,h⟩,_⟩ := root_observed p
  rw [eq]
  rw [k.rules] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨_,_,.empty h.blankOnly⟩
  · obtain ⟨l,tail,rfl,left,t⟩ := h.splitBlank
    obtain ⟨x,rs,rfl,ob,right⟩ := t.call no_args
    cases k with
    | number =>
      obtain ⟨_,_,body⟩ := numeric ob
      exact ⟨_,_,.padded left ob right.blankOnly body (by intro h; cases h)⟩
    | bigint =>
      obtain ⟨_,_,body⟩ := integer ob
      exact ⟨_,_,.padded left ob right.blankOnly body (fun _ => by simp)⟩

theorem Trace.spelling (h : Trace k node n z) : Spelling node.text n z := by
  cases h with
  | empty pad =>
    rw [tree_text]
    exact .empty pad.whiteText
  | padded left _ right form _ =>
    rw [tree_text,List.flatMap_append,List.flatMap_cons,←List.append_assoc]
    exact .padded left.whiteText form right.whiteText

theorem Trace.integer (h : Trace .bigint node n z) : z ≠ none := by
  cases h with
  | empty => simp
  | padded _ _ _ _ ok => exact ok rfl

theorem Trace.units {p : RuntimeParse k.goal s} (h : Trace k (root p) n z) :
    Spelling (s.val.map Fin.val) n z := by
  have form := h.spelling
  rw [(root_observed p).2] at form
  rw [code_units _ form.allowed]
  exact form

theorem number_parse (form : Spelling (s.val.map Fin.val) n z) :
    Nonempty (RuntimeParse .StringNumericLiteral s) := by
  obtain ⟨eq,ok⟩ := form.values.1 (fun _ _ => false)
  exact number_complete _ _ (eq ▸ ok)

theorem integer_parse (form : Spelling (s.val.map Fin.val) n (some i)) :
    Nonempty (RuntimeParse .StringIntegerLiteral s) :=
  bigint_complete s form.values.2

/-- Any BigInt spelling also has a Number derivation. No claim that their
two values agree after rounding is needed. -/
theorem number_of_integer (p : RuntimeParse .StringIntegerLiteral s) :
    Nonempty (RuntimeParse .StringNumericLiteral s) := by
  obtain ⟨_,_,h⟩ := trace (k := .bigint) p
  exact number_parse (h.units (k := .bigint) (p := p))

theorem number_iff_spelling (s : JSString) :
    Nonempty (RuntimeParse .StringNumericLiteral s) ↔
      ∃ n z, Spelling (s.val.map Fin.val) n z := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨_,_,h⟩ := trace (k := .number) p
    exact ⟨_,_,h.units (k := .number) (p := p)⟩
  · rintro ⟨_,_,h⟩
    exact number_parse h

theorem integer_iff_spelling (s : JSString) :
    Nonempty (RuntimeParse .StringIntegerLiteral s) ↔
      ∃ n i, Spelling (s.val.map Fin.val) n (some i) := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨_,z,h⟩ := trace (k := .bigint) p
    cases z with
    | none => exact (h.integer rfl).elim
    | some _ => exact ⟨_,_,h.units (k := .bigint) (p := p)⟩
  · rintro ⟨_,_,h⟩
    exact integer_parse h

end Ecma262.StringNumericAudit
