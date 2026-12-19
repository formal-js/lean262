module

public import Ecma262.StringNumericAudit.Forms

@[expose] public section

namespace Ecma262.StringNumericAudit
open Grammar Grammar.StringNumeric NumericText

variable {w f ds es xs : List Nat} {dot : Bool} {e : Int} {a : Sign}
    {n : Choice → Number} {z : Option Int} {s : JSString}

theorem Sign.member (a : Sign) (h : d ∈ ds) : d ∈ a.write ds := by
  cases a <;> simp [write,h]

theorem not_signed (mem : d ∈ xs) (bad : d ≠ 43 ∧ d ≠ 45 ∧ (d < 48 ∨ 57 < d)) :
    signedInteger xs = none := by
  cases scan : signedInteger xs with
  | none => rfl
  | some z =>
    rcases of_signed scan with ⟨a,valid,_⟩
    cases a <;> simp only [Sign.write,List.mem_cons] at mem
    · have := valid _ mem; omega
    all_goals
      have := valid d (Or.resolve_left mem (by omega))
      omega

theorem Exponent.chars (p : Exponent es e) : DecimalChars es := by
  cases p with
  | absent => simp [DecimalChars]
  | present mark ds =>
    cases ds with
    | digits a valid _ =>
      intro d mem
      rcases List.mem_cons.mp mem with rfl|mem
      · omega
      cases a <;> simp only [Sign.write,List.mem_cons] at mem
      · have := valid d mem; omega
      all_goals
        rcases mem with rfl|mem
        · omega
        have := valid d mem; omega

theorem Mantissa.head (m : Mantissa w f dot) :
    ∃ c cs, mantissa w f dot = c :: cs ∧ 46 ≤ c ∧ c ≤ 57 := by
  cases w with
  | nil =>
    cases dot with
    | false => exact (m.nonempty (by simp [m.nodot rfl])).elim
    | true => exact ⟨46,f,rfl,by decide,by decide⟩
  | cons x xs =>
    have valid := m.whole x (.head _)
    cases dot
    · exact ⟨x,xs,rfl,by omega,by omega⟩
    · exact ⟨x,xs ++ 46 :: f,rfl,by omega,by omega⟩

theorem Mantissa.chars (m : Mantissa w f dot) : DecimalChars (mantissa w f dot) := by
  have valid {xs} (v : DecimalMV.Valid xs) : DecimalChars xs := by
    intro d hd
    have := v d hd; omega
  cases dot with
  | false => exact valid m.whole
  | true => exact (valid m.whole).append (DecimalChars.append (xs := [46])
      (by simp [DecimalChars]) (valid m.fraction))

theorem Mantissa.signless (m : Mantissa w f dot) :
    sign (mantissa w f dot ++ es) = (false,mantissa w f dot ++ es) := by
  obtain ⟨d,ds,eq,lo,hi⟩ := m.head
  rw [eq,List.cons_append]
  unfold sign
  split <;> first | rfl | (simp_all only [List.cons.injEq]; omega)

theorem Mantissa.integer (m : Mantissa w f dot) (exp : Exponent es e) (a : Sign) :
    signedInteger (a.write (mantissa w f dot ++ es)) =
      if dot || !es.isEmpty then none else some (a.integer w) := by
  cases dot with
  | true =>
    exact not_signed (d := 46) (a.member (by simp [mantissa])) (by decide)
  | false =>
    cases exp with
    | present mark _ =>
      exact not_signed (a.member (List.mem_append_right _ (.head _))) (by omega)
    | absent =>
      have ne : w ≠ [] := by simpa [m.nodot rfl] using m.nonempty
      rw [List.append_nil]
      exact signed_integer _ _ _ (a.read (sign_decimal m.whole)) m.whole ne

theorem Mantissa.finite_eq (m : Mantissa w f dot) (a : Sign) (choice : Choice) :
    finite a w f e choice = a.number ((decimalParts w f e).round choice) := by
  have valid : DecimalMV.Valid (decimalParts w f e).digits :=
    fun d h => (List.mem_append.mp h).elim (m.whole d) (m.fraction d)
  rw [DecimalMV.round_eq _ _ valid]
  rfl

/-- The scanner results here are for the unpadded middle nonterminal. -/
structure Values (xs : List Nat) (n : Choice → Number) (z : Option Int) : Prop where
  plain : Plain xs
  ne : xs ≠ []
  numeric : ∀ choice, n choice ≠ .nan
  number : ∀ choice, (match nonDecimal xs with
      | some k => Number.ofInt k
      | none => (decimalNumber choice xs).getD .nan) = n choice
  integer : ((nonDecimal xs).map Int.ofNat <|> signedInteger xs) = z

theorem Middle.values (h : Middle xs n z) : Values xs n z := by
  cases h with
  | radix base =>
    have scan := base.scanned
    refine ⟨(nondecimal_scan scan).1,?_,fun _ => rounded_not_nan _ _ _ _,?_,?_⟩
    · intro eq; rw [eq] at scan; contradiction
    · intro choice; rw [scan]
    · rw [scan]; rfl
  | infinity a =>
    cases a <;> exact ⟨by simp [Plain,Sign.write,infinityText],by decide,fun _ => by simp,
      fun _ => rfl,rfl⟩
  | @decimal w f dot es e a m exp =>
    have chars : DecimalChars (a.write (mantissa w f dot ++ es)) := by
      have h := m.chars.append exp.chars
      cases a with
      | absent => exact h
      | plus => exact DecimalChars.append (xs := [43]) (by simp [DecimalChars]) h
      | minus => exact DecimalChars.append (xs := [45]) (by simp [DecimalChars]) h
    refine ⟨chars.plain,?_,?_,?_,?_⟩
    · obtain ⟨d,ds,eq,_⟩ := m.head
      cases a <;> simp [Sign.write,eq]
    · intro choice
      let pair := DecimalMV.chosen choice (decimalParts w f e)
      change a.number (DecimalMV.toNumber pair.1 pair.2) ≠ .nan
      have numeric : DecimalMV.toNumber pair.1 pair.2 ≠ .nan := by
        unfold DecimalMV.toNumber
        exact rounded_not_nan _ _ _ _
      exact (show ∀ (a : Sign) (x : Number), x ≠ .nan → a.number x ≠ .nan from by
        intro sign x ok
        cases sign with
        | absent | plus => exact ok
        | minus => exact non_nan_minus ok) a _ numeric
    · intro choice
      have scan := decimal_scanner choice m.whole m.fraction m.nodot m.nonempty exp.scanned
        (a.read m.signless)
      rw [chars.no_base,m.finite_eq,scan]; rfl
    · rw [chars.no_base,m.integer exp]; rfl

theorem Spelling.allowed (h : Spelling xs n z) : Allowed xs := by
  cases h with
  | empty all => exact fun d hd => white_range (all d hd)
  | padded before body after => exact allowed_pad before body.values.plain after

theorem Spelling.values (h : Spelling (s.val.map Fin.val) n z) :
    (∀ choice, stringToNumber choice s = n choice ∧ n choice ≠ .nan) ∧
    stringToBigInt s = z := by
  generalize raw : s.val.map Fin.val = us at h
  cases h with
  | empty all =>
    have empty := trim_body s us [] [] (by simpa using raw) all
      (by simp) (by simp)
    exact ⟨fun c => ⟨(empty_or_white c _ empty).1,by simp [Number.zero]⟩,
      (empty_or_white (fun _ _ => false) _ empty).2⟩
  | @padded l xs _ _ r before body after =>
    have info := body.values
    have clean := trim_body _ _ _ _ raw before after info.plain.clean
    refine ⟨fun choice => ⟨?_,info.numeric choice⟩,?_⟩
    · unfold stringToNumber
      rw [clean]
      cases xs with
      | nil => exact (info.ne rfl).elim
      | cons _ _ => exact info.number _
    · unfold stringToBigInt
      rw [clean]
      cases xs with
      | nil => exact (info.ne rfl).elim
      | cons _ _ => exact info.integer

end Ecma262.StringNumericAudit
