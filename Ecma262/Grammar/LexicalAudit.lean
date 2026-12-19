module

public import Ecma262.Grammar.ParseFailure
public import Ecma262.Grammar.Literal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar

namespace ASI

/-- Changing the lexical goal after a virtual semicolon can change a
token. It cannot make the scanner skip a comment or whitespace. -/
private theorem trivia_excludes_emit
    (a : lexicalContext c goal args before first r₁ t₁)
    (x : Longest c (chooseGoal first r₁ t₁) src left tail)
    (skip : trivia c src tail)
    (b : lexicalContext c goal args (whenInserted inserted before) first r₂ t₂)
    (probe : inserted = true → lookaheadAtInsertion c goal args before first pending src right)
    (y : Longest c (chooseGoal first r₂ t₂) src right rest)
    (keep : ¬trivia c src rest) : False := by
  cases inserted with
  | false =>
    obtain ⟨_,rfl⟩ := Ecma262.Grammar.ParseFailure.same_chunk a b x y
    exact keep skip
  | true =>
    obtain ⟨_,_,_,_,old,scan,actual,_⟩ := probe rfl
    obtain ⟨_,rfl⟩ := Ecma262.Grammar.ParseFailure.same_chunk a old x scan
    exact actual skip

theorem masks_equal (i j : Bool) (a b : List Bool)
    (h : emitMask i ++ a = emitMask j ++ b) : i = j ∧ a = b := by
  cases i <;> cases j <;> simp_all [emitMask]

/-- The source and insertion mask determine the entire token stream,
including preceding trivia and line breaks. The two derivations do
not have to assume the same list of lexical goals. -/
theorem Lexed.deterministic
    (a : Lexed c goal args before first pending gs source xs marks)
    (b : Lexed c goal args before first pending gs' source ys marks) : xs = ys := by
  induction a generalizing gs' ys with
  | eof =>
    cases b with
    | eof => rfl
    | discard _ step _ _ | emit _ _ step _ _ =>
      exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
  | discard ctx step skip next ih =>
    cases b with
    | eof => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard ctx' step' _ more =>
      obtain ⟨rfl,rfl⟩ := Ecma262.Grammar.ParseFailure.same_chunk ctx ctx' step step'
      exact ih more
    | emit ctx' probe step' keep _ =>
      exact False.elim (trivia_excludes_emit ctx step skip ctx' probe step' keep)
  | emit ctx probe step keep next ih =>
    generalize eq : emitMask _ ++ _ = fixed at b
    cases b with
    | eof => exact False.elim (Nat.not_lt_zero _ (ParseFailure.shorter step))
    | discard ctx' step' skip _ =>
      exact False.elim (trivia_excludes_emit ctx' step' skip ctx probe step keep)
    | emit ctx' probe' step' keep' more =>
      obtain ⟨rfl,rfl⟩ := masks_equal _ _ _ _ eq
      obtain ⟨rfl,rfl⟩ := Ecma262.Grammar.ParseFailure.same_chunk ctx ctx' step step'
      rw [ih more]

/-- Once ASI has fixed the mask, the complete token stream (including
insertions) is independent of both the lexer and grammar witnesses. -/
theorem Lexed.augmented
    (a : Lexed c goal args before first pending gs source xs marks)
    (b : Lexed c goal args before first pending gs' source ys marks)
    (u : Steps c goal args before xs us marks roles₁)
    (v : Steps c goal args before ys vs marks roles₂) : us = vs := by
  rw [← ParseFailure.replay_steps u, ← ParseFailure.replay_steps v,a.deterministic b]

end ASI

namespace LexicalAudit

private theorem expand (p : Derivation c (productions c) env [.call nt args] ts rest) :
    ∃ r ∈ productions c nt, Derives c (bindArgs c env args) r.rhs ts rest := by
  cases p with
  | call member _ sub _ next => cases next; exact ⟨_,member,⟨sub⟩⟩

private theorem singleChar (p : CodePoint) (tail : Source)
    (d : Derivation c g env [.char cls] (input (p :: tail)) rest) :
    cls.accepts p = true ∧ rest = input tail := by
  cases d with
  | char ok done => cases done; exact ⟨ok,rfl⟩

private theorem singleText (p : CodePoint) (tail : Source)
    (d : Derivation c g env [.chars [n]] (input (p :: tail)) rest) :
    p.val = n ∧ rest = input tail := by
  generalize eq : input (p :: tail) = ts at d
  cases d with
  | @chars _ _ _ _ _ ps h done =>
    cases done
    rcases ps with _|⟨q,_|⟨z,zs⟩⟩ <;> simp [input] at h eq
    exact ⟨eq.1 ▸ h,eq.2.symm⟩

def charGoal (start : Bool) : NT := if start then .IdentifierStartChar else .IdentifierPartChar

theorem char_allowed (p : CodePoint) (tail : Source)
    (recognized : lexical c (charGoal start) (p :: tail) rest) :
    identifierCharAllowed start p = true ∧ rest = tail := by
  obtain ⟨d⟩ := recognized
  obtain ⟨r,mem,⟨sub⟩⟩ := expand d
  suffices identifierCharAllowed start p = true ∧ input rest = input tail from by
    refine ⟨this.1,?_⟩
    have h := congrArg (List.flatMap Token.text) this.2
    simpa [input,List.flatMap_map] using h
  cases start with
  | true =>
    change r ∈ rulesIdentifierStartChar at mem
    simp only [rulesIdentifierStartChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · obtain ⟨s,mem,⟨leaf⟩⟩ := expand sub
      change s ∈ rulesUnicodeIDStart at mem
      simp only [rulesUnicodeIDStart,List.mem_singleton] at mem
      subst s
      obtain ⟨ok,eq⟩ := singleChar p tail leaf
      exact ⟨Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr ok))),eq⟩
    · obtain ⟨ok,eq⟩ := singleText p tail sub
      exact ⟨Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr ok)),eq⟩
    · obtain ⟨ok,eq⟩ := singleText p tail sub
      exact ⟨Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr ok)))),eq⟩
  | false =>
    change r ∈ rulesIdentifierPartChar at mem
    simp only [rulesIdentifierPartChar,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · obtain ⟨s,mem,⟨leaf⟩⟩ := expand sub
      change s ∈ rulesUnicodeIDContinue at mem
      simp only [rulesUnicodeIDContinue,List.mem_singleton] at mem
      subst s
      obtain ⟨ok,eq⟩ := singleChar p tail leaf
      exact ⟨Bool.or_eq_true_iff.mpr (.inr ok),eq⟩
    · obtain ⟨ok,eq⟩ := singleText p tail sub
      exact ⟨Bool.or_eq_true_iff.mpr (.inl (beq_iff_eq.mpr ok)),eq⟩

theorem allowed_char (c : Config) (tail : Source) (ok : identifierCharAllowed start p = true) :
    lexical c (charGoal start) (p :: tail) tail := by
  cases start with
  | true =>
    change lexical c .IdentifierStartChar (p :: tail) tail
    simp only [identifierCharAllowed,ite_true,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with dollar|underscore|idStart
    · exact ⟨Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.tail _ (.head _)) (by simp) (.chars (ps := [p]) (ts := input tail)
          (by simp [dollar]) .done) rfl .done⟩
    · exact ⟨Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.tail _ (.tail _ (.head _))) (by simp) (.chars (ps := [p]) (ts := input tail)
          (by simp [underscore]) .done) rfl .done⟩
    · refine ⟨Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done⟩
      exact Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.char idStart .done) rfl .done
  | false =>
    change lexical c .IdentifierPartChar (p :: tail) tail
    simp only [identifierCharAllowed, Bool.false_eq_true, ite_false,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with dollar|idContinue
    · exact ⟨Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.tail _ (.head _)) (by simp) (.chars (ps := [p]) (ts := input tail)
          (by simp [dollar]) .done) rfl .done⟩
    · refine ⟨Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) ?_ rfl .done⟩
      exact Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
        (.head _) (by simp) (.char idContinue .done) rfl .done

/-- The early-error check on an escaped code point uses exactly the
unescaped production, including the distinct rules for $ and _. -/
theorem char_iff (c : Config) (start : Bool) (p : CodePoint) (tail rest : Source) :
    lexical c (charGoal start) (p :: tail) rest ↔
      identifierCharAllowed start p = true ∧ rest = tail :=
  ⟨char_allowed _ _,fun ⟨ok,eq⟩ => eq.symm ▸ allowed_char c tail ok⟩

-- A call with no grammar arguments does not inherit caller parameters.
private def changeEnv (p : Derivation c g env [.call nt []] ts rest) :
    Derivation c g env' [.call nt []] ts rest := by
  cases p with
  | call rule ok sub check next => cases next; exact .call rule ok sub check .done

theorem identifier_start (c : Config) (tail : Source) (ok : identifierCharAllowed true p = true) :
    lexical c .IdentifierStart (p :: tail) tail := by
  obtain ⟨d⟩ := allowed_char c tail ok
  exact ⟨Derivation.call (part := input [p]) (ts := input tail) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) (changeEnv d) rfl .done⟩

theorem decimal_digit (c : Config) (tail : Source) (digit : 48 ≤ p.val ∧ p.val ≤ 57) :
    lexical c .DecimalDigit (p :: tail) tail := by
  have mem : Rule.mk [] [.chars [p.val]] .always ∈ productions c .DecimalDigit := by
    change _ ∈ rulesDecimalDigit
    have h : p.val = 48 ∨ p.val = 49 ∨ p.val = 50 ∨ p.val = 51 ∨ p.val = 52 ∨
        p.val = 53 ∨ p.val = 54 ∨ p.val = 55 ∨ p.val = 56 ∨ p.val = 57 := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
      repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact ⟨Derivation.call (part := input [p]) (ts := input tail) mem
    (by simp) (.chars (ps := [p]) (ts := input tail) rfl .done) rfl .done⟩

end LexicalAudit

/-- Numeric literals cannot be adjacent to an unescaped identifier start
or a decimal digit. The scanner also rules out escaped starts via afterNumber. -/
theorem Longest.afterNumeric (step : Longest c g src chunk (p :: tail))
    (number : lexical c .NumericLiteral src (p :: tail)) :
    identifierCharAllowed true p = false ∧ ¬ (48 ≤ p.val ∧ p.val ≤ 57) := by
  have boundary := step.afterNumber number tail
  exact ⟨Bool.eq_false_iff.mpr fun h =>
    boundary.1 (LexicalAudit.identifier_start c tail h),
    fun h => boundary.2 (LexicalAudit.decimal_digit c tail h)⟩

namespace LexicalAudit

-- Record a lexical subderivation together with just its matched spelling.
-- Its unmatched suffix remains in scope for any lookahead checks.
private def Consumes (c : Config) (env : Env) (body : List Atom) (text : List Nat) : Prop :=
  ∃ part rest : Stream, spelling part = text ∧ Derives c env body (part ++ rest) rest

private theorem Consumes.ofLex (lex : lexical c nt src rest) (parts : src = chunk ++ rest) :
    Consumes c (fun _ => false) [.call nt []] (chunk.map Fin.val) := by
  refine ⟨input chunk,input rest,?_,?_⟩
  · exact Ecma262.Grammar.spelling_of_input _
  · rw [parts] at lex
    simpa [lexical,input] using lex

private theorem Consumes.done (matched : Consumes c env [] text) : text = [] := by
  obtain ⟨part,rest,rfl,⟨d⟩⟩ := matched
  generalize eq : part ++ rest = ts at d
  cases d
  have empty : part = [] := List.append_cancel_right (eq.trans (List.nil_append rest).symm)
  subst part
  rfl

private theorem Consumes.chars (matched : Consumes c env (.chars ps :: tail) text) :
    ∃ rest, text = ps ++ rest ∧ Consumes c env tail rest := by
  obtain ⟨part,rest,rfl,⟨d⟩⟩ := matched
  generalize eq : part ++ rest = ts at d
  cases d with
  | @chars _ _ _ ts _ xs h next =>
    obtain ⟨sub,rfl⟩ := next.suffix
    rw [←List.append_assoc] at eq
    have partEq := List.append_cancel_right eq
    refine ⟨spelling sub,?_,sub,rest,rfl,⟨next⟩⟩
    rw [partEq,← h]
    change List.flatMap _ _ = _
    simp only [List.flatMap_append]
    exact congrArg (· ++ spelling sub) (Ecma262.Grammar.spelling_of_input xs)

private theorem Consumes.call (matched : Consumes c env (.call nt args :: tail) text) :
    ∃ first rest, text = first ++ rest ∧
      (∃ r ∈ productions c nt,
        (∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b) ∧
        r.check.holds c first = true ∧ Consumes c (bindArgs c env args) r.rhs first) ∧
      Consumes c env tail rest := by
  obtain ⟨part,rest,rfl,⟨d⟩⟩ := matched
  generalize eq : part ++ rest = ts at d
  cases d with
  | @call _ _ _ first _ _ _ _ rule guard sub check next =>
    obtain ⟨part',rfl⟩ := next.suffix
    rw [←List.append_assoc] at eq
    have partEq := List.append_cancel_right eq
    refine ⟨_,_,?_,⟨_,rule,guard,check,_,_,rfl,⟨sub⟩⟩,part',rest,rfl,⟨next⟩⟩
    simp [partEq,spelling]

private theorem Consumes.only (matched : Consumes c env [.call nt args] text) :
    ∃ r ∈ productions c nt,
      (∀ p b, (p,b) ∈ r.conditions → bindArgs c env args p = b) ∧
      r.check.holds c text = true ∧ Consumes c (bindArgs c env args) r.rhs text := by
  obtain ⟨x,y,rfl,sub,done⟩ := matched.call
  simpa [done.done] using sub

private def Hex (x : Nat) : Prop :=
  48 ≤ x ∧ x ≤ 57 ∨ 65 ≤ x ∧ x ≤ 70 ∨ 97 ≤ x ∧ x ≤ 102

private theorem Consumes.digit (matched : Consumes c env (.call .HexDigit [] :: more) text) :
    ∃ x rest, text = x :: rest ∧ Hex x ∧ Consumes c env more rest := by
  obtain ⟨first,rest,rfl,⟨r,mem,_,_,sub⟩,tail⟩ := matched.call
  change r ∈ rulesHexDigit at mem
  have shape : ∃ x, r.rhs = [.chars [x]] ∧ Hex x := by
    simp only [rulesHexDigit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨_,rfl,?_⟩ <;> unfold Hex <;> omega
  obtain ⟨x,shape,good⟩ := shape
  rw [shape] at sub
  obtain ⟨_,rfl,done⟩ := sub.chars
  rw [done.done]
  exact ⟨x,rest,rfl,good,tail⟩

private theorem Consumes.digits (matched : Consumes c env
    [.call .HexDigits args] text) (off : bindArgs c env args .Sep = false) :
    text ≠ [] ∧ ∀ x ∈ text, Hex x := by
  obtain ⟨r,mem,guard,_,sub⟩ := matched.only
  change r ∈ rulesHexDigits at mem
  simp only [rulesHexDigits,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · obtain ⟨x,_,rfl,h,done⟩ := sub.digit
    simp [done.done,h]
  · obtain ⟨first,rest,rfl,⟨r,rule,g,test,firstMatch⟩,tail⟩ := sub.call
    obtain ⟨x,_,rfl,h,done⟩ := tail.digit
    have matchFirst : Consumes c (bindArgs c env args) [.call .HexDigits [.pass .Sep]] first := by
      obtain ⟨part,suffix,rfl,⟨d⟩⟩ := firstMatch
      exact ⟨part,suffix,rfl,⟨.call rule g d test .done⟩⟩
    have firstOk := matchFirst.digits (by exact off)
    simp [done.done]
    rintro y (mem|rfl)
    · exact firstOk.2 _ mem
    · exact h
  · exact False.elim (Bool.noConfusion (off.symm.trans (guard .Sep true (.head _))))
termination_by text.length
decreasing_by subst_vars; simp

private theorem Consumes.four (matched : Consumes c env [.call .Hex4Digits []] text) :
    text.length = 4 ∧ ∀ x ∈ text, Hex x := by
  obtain ⟨r,mem,_,_,sub⟩ := matched.only
  change r ∈ rulesHex4Digits at mem
  simp only [rulesHex4Digits,List.mem_singleton] at mem
  subst r
  obtain ⟨a,_,rfl,ha,sub⟩ := sub.digit
  obtain ⟨b,_,rfl,hb,sub⟩ := sub.digit
  obtain ⟨d,_,rfl,hd,sub⟩ := sub.digit
  obtain ⟨e,_,rfl,he,done⟩ := sub.digit
  simp [done.done]
  exact ⟨ha,hb,hd,he⟩

private def val16 (x : Nat) := if x ≤ 57 then x-48 else if x ≤ 70 then x-55 else x-87

private theorem Hex.value (h : Hex x) :
    NumericText.digitValue x = val16 x ∧ val16 x < 16 := by
  unfold Hex at h
  unfold NumericText.digitValue val16
  repeat' first | omega | split

private theorem foldHex (text : List Nat) (n : Nat) (hex : ∀ x ∈ text, Hex x) :
    text.foldlM (m := Option) (fun acc x => do
      let d := NumericText.digitValue x
      guard (d < 16)
      return acc * 16 + d) n =
    some (text.foldl (fun acc x => 16 * acc + val16 x) n) := by
  induction text generalizing n with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp hex
    rw [List.foldlM_cons,List.foldl_cons,hx.value.1]
    simp only [guard,hx.value.2,ite_true,Nat.mul_comm n 16]
    exact ih _ tail

private theorem readHex (text : List Nat) (nonempty : text ≠ []) (hex : ∀ x ∈ text, Hex x) :
    NumericText.readDigits ⟨16,by decide⟩ text = some (numeralValue 16 text) := by
  unfold NumericText.readDigits
  have ne : text.isEmpty = false := by cases text <;> first | rfl | contradiction
  simp only [ne,Bool.not_false,guard,ite_true]
  exact foldHex text 0 hex

private theorem boundHex (text : List Nat) (n : Nat) (hex : ∀ x ∈ text, Hex x) :
    text.foldl (fun acc x => 16 * acc + val16 x) n < (n+1) * 16^text.length := by
  induction text generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp hex
    rw [List.foldl_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm (16^xs.length) 16,←Nat.mul_assoc]
    apply Nat.lt_of_lt_of_le (ih _ tail)
    have := hx.value.2
    exact Nat.mul_le_mul_right _ (by omega)

private theorem Consumes.braced (matched : Consumes c env (.call .CodePoint [] :: tail) text) :
    ∃ ds rest, text = ds ++ rest ∧ ds ≠ [] ∧
      (∀ x ∈ ds, Hex x) ∧ numeralValue 16 ds ≤ 0x10ffff ∧ Consumes c env tail rest := by
  obtain ⟨ds,rest,rfl,⟨r,mem,_,check,sub⟩,more⟩ := matched.call
  change r ∈ rulesCodePoint at mem
  simp only [rulesCodePoint,List.mem_singleton] at mem
  subst r
  obtain ⟨ne,hex⟩ := sub.digits rfl
  exact ⟨ds,rest,rfl,ne,hex,of_decide_eq_true check,more⟩

/-- Both forms of UnicodeEscapeSequence decode, with the same value
as the hexadecimal MV used by the generated CodePoint side condition.
Surrogate code points are retained here. IdentifierStartChar and
IdentifierPartChar are separate early-error checks on that value. -/
theorem unicodeEscape_value (matched : lexical c .UnicodeEscapeSequence src rest)
    (parts : src = chunk ++ rest) :
    ∃ ds p, (chunk.map Fin.val = 117 :: ds ∧ ds.length = 4 ∨
      chunk.map Fin.val = 117 :: 123 :: (ds ++ [125])) ∧
      unicodeEscape (chunk.map Fin.val) = some p ∧ p.val = numeralValue 16 ds := by
  obtain ⟨r,mem,_,_,sub⟩ := (Consumes.ofLex matched parts).only
  change r ∈ rulesUnicodeEscapeSequence at mem
  simp only [rulesUnicodeEscapeSequence,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · obtain ⟨ds,eq,digits⟩ := sub.chars
    obtain ⟨len,hex⟩ := digits.four
    have bound : numeralValue 16 ds < 1114112 := by
      have upper := boundHex ds 0 hex
      rw [len] at upper
      exact Nat.lt_trans upper (by decide)
    have ne : ds ≠ [] := by intro h; simp [h] at len
    refine ⟨ds,⟨_,bound⟩,.inl ⟨eq,len⟩,?_,rfl⟩
    rw [eq]
    rcases ds with _|⟨first,ds⟩
    · contradiction
    have h := hex first List.mem_cons_self
    have neq : first ≠ 123 := by unfold Hex at h; omega
    unfold unicodeEscape
    simp only [List.cons_append,List.nil_append]
    split
    · rename_i eq
      exact False.elim (neq (List.cons.inj (List.cons.inj eq).2).1)
    · rename_i eq
      cases eq
      simp [readHex _ ne hex,asPoint,bound]
    · rename_i h
      exact False.elim (h _ rfl)
  · obtain ⟨body,eq,point⟩ := sub.chars
    obtain ⟨ds,_,rfl,ne,hex,upper,more⟩ := point.braced
    obtain ⟨_,rfl,done⟩ := more.chars
    rw [done.done] at eq
    have bound : numeralValue 16 ds < 1114112 := Nat.lt_succ_of_le upper
    refine ⟨ds,⟨_,bound⟩,.inr eq,?_,rfl⟩
    rw [eq]
    simp [unicodeEscape,readHex _ ne hex,asPoint,bound]

/-- A slash or right brace can cause a change of tokenization between
different lexical goals. A test on such a token must not depend on
tokens beyond the boundary currently being scanned. -/
def boundary (text : List Nat) : Bool :=
  text.head? == some 47 || text.head? == some 125

/-- No syntactic lookahead can inspect a token beyond one of these
positions. This also covers a hypothetical inserted semicolon. -/
def barrier (text : List Nat) : Bool := boundary text || text == [59]

def independent : List Look → Bool
  | [] => true
  | .noLT :: rest => independent rest
  | .word words :: rest =>
    (rest.isEmpty || words.all (fun w => !barrier w)) && independent rest

theorem ahead_suffix (safe : independent look = true)
    (special : barrier (t.text.map Fin.val) = true)
    (before left right : Stream) :
    ahead look (before ++ t :: left) = ahead look (before ++ t :: right) := by
  induction look generalizing before with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | noLT =>
      have eq : sameLine (before ++ t :: left) = sameLine (before ++ t :: right) := by
        cases before <;> rfl
      rw [ahead,ahead,eq,ih safe]
    | word words =>
      obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp safe
      cases before with
      | cons x xs => simp only [List.cons_append,ahead,ih more]
      | nil =>
        cases rest with
        | nil => rfl
        | cons x xs =>
          have absent : words.contains (t.text.map Fin.val) = false := by
            refine Bool.eq_false_iff.mpr ?_
            intro present
            have not := List.all_eq_true.mp first _ (List.contains_iff_mem.mp present)
            simp [special] at not
          simp only [List.nil_append,ahead,absent,Bool.false_and]

def syntactic (nt : NT) : Bool :=
  decide (NT.IdentifierReference.ctorIdx ≤ nt.ctorIdx ∧ nt.ctorIdx ≤ NT.NativeFunctionAccessor.ctorIdx)

def syntaxAtoms : Atom → Bool
  | .call nt _ => syntactic nt
  | .token nt _ => [NT.IdentifierName,.PrivateIdentifier,.NumericLiteral,.StringLiteral,
      .RegularExpressionLiteral,.BooleanLiteral,.NullLiteral,.TemplateHead,.TemplateMiddle,
      .TemplateTail,.NoSubstitutionTemplate].contains nt
  | .word text => !text.isEmpty
  | .noLT => true
  | .opt atom => syntaxAtoms atom
  | .look _ alternatives => alternatives.all independent
  | .chars _ | .char _ => false

def syntaxRule (nt : NT) (r : Rule) : Bool :=
  r.rhs.all syntaxAtoms && match r.check with
    | .always => true
    | .exclude words => nt == .Identifier && words == ReservedWord &&
      match r.rhs with
      | [.token .IdentifierName []] => true
      | _ => false
    | _ => false

/-- The generated block from IdentifierReference through NativeFunctionAccessor
is precisely the contiguous group of single-colon nonterminals. The
certificate checks that every call stays inside it, only token atoms
enter the lexical grammar, and every lookahead has the property above.
The sole context check on a matched span is the ReservedWord exclusion. -/
def syntaxCertificate (c : Config) : Bool :=
  (List.range' NT.IdentifierReference.ctorIdx
    (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx)).all fun i =>
      let nt := NT.ofNat i
      (productions c nt).all (syntaxRule nt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem all_syntax (c : Config) : syntaxCertificate c = true := by
  cases c with
  | mk annex _ strict _ _ _ => cases annex <;> cases strict <;> rfl

theorem syntax_rule (syn : syntactic nt = true) (member : r ∈ productions c nt) :
    syntaxRule nt r = true := by
  have all := all_syntax c
  unfold syntaxCertificate at all
  have index : nt.ctorIdx ∈ List.range' NT.IdentifierReference.ctorIdx
      (NT.NativeFunctionAccessor.ctorIdx + 1 - NT.IdentifierReference.ctorIdx) := by
    have bounds := of_decide_eq_true syn
    simp only [List.mem_range'_1]
    omega
  have checks := List.all_eq_true.mp all _ index
  rw [Ecma262.Grammar.NT.ofNat_ctorIdx] at checks
  exact List.all_eq_true.mp checks r member

/-- A slash, division-assignment, regexp, right brace, TemplateMiddle,
TemplateTail, or semicolon can be the last token in the lookahead buffer for any
syntactic production, including Annex B extensions. -/
theorem syntax_lookahead (syn : syntactic nt = true) (member : r ∈ productions c nt)
    (look : Atom.look polarity alternatives ∈ r.rhs)
    (special : barrier (t.text.map Fin.val) = true)
    (before left right : Stream) :
    alternatives.any (fun a => ahead a (before ++ t :: left)) =
      alternatives.any (fun a => ahead a (before ++ t :: right)) := by
  have all := (Bool.and_eq_true_iff.mp (syntax_rule syn member)).1
  have tests := List.all_eq_true.mp all _ look
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro a
  apply and_congr_right
  intro mem
  rw [ahead_suffix (List.all_eq_true.mp tests a mem) special before left right]



theorem suffixPart {ts part rest other : Stream} (eq : ts = part ++ rest) (tail : ts = other ++ rest) :
    part = other := List.append_cancel_right (eq.symm.trans tail)

/-- If a syntax derivation ends before a lookahead barrier, changing
the source after that token preserves the match. This transports every
lookahead within nested productions, not just the last test. -/
theorem changeTail (d : Derivation c (productions c) env body ts rest)
    (syntaxOK : body.all syntaxAtoms = true)
    (special : barrier (t.text.map Fin.val) = true)
    (right : Stream) (matched : ts = part ++ rest) (leftover : rest = before ++ t :: left) :
    Derives c env body (part ++ (before ++ t :: right)) (before ++ t :: right) := by
  induction d generalizing before part with
  | done =>
    have eq : part = [] := suffixPart matched rfl
    subst part
    exact ⟨.done⟩
  | @word _ _ _ _ _ x text next ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = x :: sub := suffixPart matched (congrArg (x :: ·) tail)
    subst part
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 tail leftover
    exact ⟨.word text h⟩
  | @token _ _ _ _ _ _ x lex next _ ih =>
    obtain ⟨sub,tail⟩ := next.suffix
    have eq : part = x :: sub := suffixPart matched (congrArg (x :: ·) tail)
    subst part
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 tail leftover
    exact ⟨.token lex h⟩
  | noLT same next ih =>
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 matched leftover
    refine ⟨.noLT ?_ h⟩
    rw [matched,leftover] at same
    cases part <;> cases before <;> exact same
  | look test next ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨h⟩ := ih more matched leftover
    refine ⟨.look ?_ h⟩
    rw [matched,leftover,← List.append_assoc] at test
    rw [← test,← List.append_assoc]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    apply exists_congr
    intro a
    apply and_congr_right
    intro mem
    rw [ahead_suffix (List.all_eq_true.mp ok a mem) special _ right left]
  | skip next ih =>
    obtain ⟨h⟩ := ih (Bool.and_eq_true_iff.mp syntaxOK).2 matched leftover
    exact ⟨.skip h⟩
  | take next ih =>
    obtain ⟨h⟩ := ih syntaxOK matched leftover
    exact ⟨.take h⟩
  | @call nt rule env args chunk tail body rest member enabled sub check next inner later =>
    obtain ⟨front,eq⟩ := next.suffix
    have partEq : part = chunk ++ front :=
      suffixPart matched (by rw [eq,List.append_assoc])
    subst part
    obtain ⟨syn,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨h⟩ := later more eq leftover
    have htail : tail = (front ++ before) ++ t :: left := by
      rw [eq,leftover,List.append_assoc]
    obtain ⟨k⟩ := inner (Bool.and_eq_true_iff.mp (syntax_rule syn member)).1
      (part := chunk) rfl htail
    rw [List.append_assoc] at k
    rw [List.append_assoc]
    exact ⟨.call member enabled k check h⟩
  | chars | char => contradiction

open ASI

theorem single_token_tail (p : Derives c env [.token nt params] (before ++ t :: left) left)
    (right : Stream) :
    Derives c env [.token nt params] (before ++ t :: right) right := by
  obtain ⟨d⟩ := p
  generalize eq : before ++ t :: left = ts at d
  cases d with
  | @token _ _ _ _ ts _ x lex next =>
    cases next
    have same : before ++ [t] = [x] :=
      List.append_cancel_right (by rw [List.append_assoc]; exact eq)
    change Derives c env [.token nt params] (before ++ ([t] ++ right)) right
    rw [← List.append_assoc,same]
    exact ⟨.token lex .done⟩

theorem acceptance (rule : syntaxRule nt r = true)
    (ok : acceptsPrefix c env r before t left) (right : Stream) :
    acceptsPrefix c env r before t right := by
  have check := (Bool.and_eq_true_iff.mp rule).2
  unfold acceptsPrefix at *
  cases h : r.check <;> rw [h] at ok check <;> try contradiction
  · trivial
  · refine ⟨?_,ok.2⟩
    have shape := (Bool.and_eq_true_iff.mp check).2
    split at shape <;> try contradiction
    rename_i eq
    rw [eq]
    rw [eq] at ok
    exact single_token_tail ok.1 right

theorem changeContinuation
    (d : Reaches c t left env parent body before role gap kind)
    (syntaxOK : body.all syntaxAtoms = true)
    (special : barrier (t.text.map Fin.val) = true)
    (right : Stream) :
    Reaches c t right env parent body before role gap kind := by
  induction d with
  | word h => exact .word h
  | token lex => exact .token lex
  | prior matched _ ih =>
    obtain ⟨ok,more⟩ := Bool.and_eq_true_iff.mp syntaxOK
    obtain ⟨d⟩ := matched
    exact .prior (changeTail d (by simpa using ok) special right rfl rfl) (ih more)
  | take _ ih =>
    have ok := (Bool.and_eq_true_iff.mp syntaxOK).1
    exact .take (ih (by simpa [syntaxAtoms] using ok))
  | call rule enabled check _ ih =>
    have good := syntax_rule (Bool.and_eq_true_iff.mp syntaxOK).1 rule
    exact .call rule enabled (acceptance good check right) (ih (Bool.and_eq_true_iff.mp good).1)
  | restricted _ ih =>
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp syntaxOK).2).1
    exact .restricted (ih (by simpa using ok))

end LexicalAudit
open LexicalAudit

/-- In a syntactic goal, the result of testing a slash or brace token
at an ASI boundary is independent of how its continuation is tokenized. -/
theorem ASI.allowed_suffix (syn : syntactic goal = true)
    (special : boundary (t.text.map Fin.val) = true) (left right : Stream) :
    ASI.allowed c goal args before t left ↔ ASI.allowed c goal args before t right := by
  constructor <;> rintro ⟨role,gap,kind,reach⟩
  · exact ⟨_,_,_,changeContinuation reach (by simpa [syntaxAtoms] using syn) (by simp [barrier,special]) right⟩
  · exact ⟨_,_,_,changeContinuation reach (by simpa [syntaxAtoms] using syn) (by simp [barrier,special]) left⟩

namespace LexicalAudit
open ASI

private theorem reachedLexeme (d : Reaches c t left env parent body before role gap kind) :
    kind = some nt → ∃ rho params, Derives c rho [.call nt params] (input t.text) [] := by
  induction d with
  | word => intro h; contradiction
  | token lex => intro h; cases h; exact ⟨_,_,lex⟩
  | prior _ _ ih | take _ ih | call _ _ _ _ ih | restricted _ ih => exact ih

theorem lexicalBoundary (kind : nt = .RegularExpressionLiteral ∨ nt = .TemplateMiddle ∨
    nt = .TemplateTail) (d : Reaches c t left env parent body before role gap (some nt)) :
    boundary (t.text.map Fin.val) = true := by
  obtain ⟨rho,params,lex⟩ := reachedLexeme d rfl
  have matched : Consumes c rho [.call nt params] (t.text.map Fin.val) :=
    ⟨input t.text,[],Ecma262.Grammar.spelling_of_input _,by simpa using lex⟩
  obtain ⟨r,mem,_,_,sub⟩ := matched.only
  rcases kind with rfl|rfl|rfl
  · change r ∈ rulesRegularExpressionLiteral at mem
    simp only [rulesRegularExpressionLiteral,List.mem_singleton] at mem
    subst r
    obtain ⟨_,eq,_⟩ := sub.chars
    rw [eq]
    rfl
  · change r ∈ rulesTemplateMiddle at mem
    simp only [rulesTemplateMiddle,List.mem_singleton] at mem
    subst r
    obtain ⟨_,eq,_⟩ := sub.chars
    rw [eq]
    rfl
  · change r ∈ rulesTemplateTail at mem
    simp only [rulesTemplateTail,List.mem_singleton] at mem
    subst r
    obtain ⟨_,eq,_⟩ := sub.chars
    rw [eq]
    rfl

end LexicalAudit

/-- The lexical goal query uses an empty continuation. For each of the
three token classes it consults, that query gives exactly the same
answer with any continuation, including the source's actual suffix. -/
theorem ASI.permits_iff (syn : syntactic goal = true)
    (kind : nt = .RegularExpressionLiteral ∨ nt = .TemplateMiddle ∨ nt = .TemplateTail)
    (suffix : Stream) :
    ASI.permits c goal args before nt ↔
      ∃ t role gap, ASI.atToken c goal args before t suffix role gap (some nt) := by
  constructor <;> rintro ⟨t,role,gap,reach⟩
  · exact ⟨_,_,_,changeContinuation reach (by simpa [syntaxAtoms] using syn)
      (by simp [barrier,lexicalBoundary kind reach]) suffix⟩
  · exact ⟨_,_,_,changeContinuation reach (by simpa [syntaxAtoms] using syn)
      (by simp [barrier,lexicalBoundary kind reach]) []⟩

end Ecma262.Grammar
