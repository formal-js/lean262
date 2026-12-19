module

public import Ecma262.Grammar.JSONScript.Number

@[expose] public section

namespace Ecma262.Grammar.JSONReader.Numeral
open JSONScript.Numeric JSONText NumericText
open StringNumeric (point tokens tokens_append)
open Runtime.JSON

/- Type-valued evidence for the decimal productions. The parse is
available to a compiled caller. Proof fields certify that it never
uses the Annex B legacy decimal alternatives. -/
abbrev Accept (c : Config) (atoms : List Atom) (xs : List Nat) :=
  ∀ (env : Env) (rest : Stream),
    { d : Derivation c (productions c) env atoms (tokens xs ++ rest) rest // clean d.forest }

structure Produces (c : Config) (nt : NT) (xs : List Nat) where
  rhs : List Atom
  member : Rule.mk [] rhs .always ∈ productions c nt
  standard : nt ≠ .LegacyOctalIntegerLiteral ∧ nt ≠ .NonOctalDecimalIntegerLiteral
  parse : Accept c rhs xs

def Accept.done : Accept c [] [] := fun _ _ => ⟨.done,by simp [clean,Derivation.forest]⟩

def Accept.skip (tail : Accept c rest xs) : Accept c (.opt a :: rest) xs := by
  intro env ts
  obtain ⟨d,h⟩ := tail env ts
  exact ⟨.skip d,h⟩

def Accept.take (tail : Accept c (a :: rest) xs) : Accept c (.opt a :: rest) xs := by
  intro env ts
  obtain ⟨d,h⟩ := tail env ts
  exact ⟨.take d,h⟩

def Accept.char (x : Nat) (bound : x < 1114112) (tail : Accept c rest xs) :
    Accept c (.chars [x] :: rest) (x::xs) := by
  intro env ts
  obtain ⟨d,h⟩ := tail env ts
  have eq : [point x].map Fin.val = [x] := by simp [point,Nat.mod_eq_of_lt bound]
  exact ⟨.chars (ps:=[point x]) (ts:=tokens xs ++ ts) eq d,clean_cons (node:=.terminal (input [point x])) ⟨rfl,rfl⟩ h⟩

def Produces.cons (head : Produces c nt xs) (args : List Argument) (tail : Accept c rest ys) :
    Accept c (.call nt args :: rest) (xs ++ ys) := by
  obtain ⟨rhs,h,standard,child⟩ := head
  intro env ts
  rw [tokens_append,List.append_assoc]
  obtain ⟨next,hn⟩ := tail env ts
  obtain ⟨sub,hs⟩ := child (bindArgs c env args) (tokens ys ++ ts)
  refine ⟨.call (part:=tokens xs) h (by simp) sub rfl next,?_⟩
  simp only [Derivation.forest]
  exact clean_cons (clean_production nt _ _ _ standard hs) hn

def Produces.single (head : Produces c nt xs) (args : List Argument) :
    Accept c [.call nt args] xs := by
  exact (List.append_nil xs) ▸ head.cons args Accept.done

def Produces.rule {rhs : List Atom} (member : Rule.mk [] rhs .always ∈ productions c nt)
    (standard : nt ≠ .LegacyOctalIntegerLiteral ∧ nt ≠ .NonOctalDecimalIntegerLiteral)
    (accept : Accept c rhs xs) : Produces c nt xs := ⟨_,member,standard,accept⟩

def decimal_digit (c : Config) (h : 48 ≤ x ∧ x ≤ 57) : Produces c .DecimalDigit [x] := by
  refine Produces.rule ?_ (by decide) (Accept.char x (by omega) Accept.done)
  change _ ∈ rulesDecimalDigit
  simp [rulesDecimalDigit]
  omega

def nonzero_digit (c : Config) (h : 49 ≤ x ∧ x ≤ 57) : Produces c .NonZeroDigit [x] := by
  refine Produces.rule ?_ (by decide) (Accept.char x (by omega) Accept.done)
  change _ ∈ rulesNonZeroDigit
  simp [rulesNonZeroDigit]
  omega


def manyRev (c : Config) (rev : List Nat) (h : DecimalMV.Valid rev.reverse)
    (ne : rev.reverse ≠ []) : Produces c .DecimalDigits rev.reverse := by
  match rev with
  | [] => contradiction
  | x :: ys =>
    rw [List.reverse_cons] at ne h ⊢
    have one := decimal_digit c (h x (by simp))
    if empty : ys.reverse = [] then
      rw [empty]
      exact Produces.rule (.head _) (by decide) (one.single [])
    else
      have earlier := manyRev c ys (fun d hd => h d (by simp [hd])) empty
      exact Produces.rule (.tail _ (.head _)) (by decide)
        (earlier.cons [.pass .Sep] (one.single []))

def many (c : Config) (h : DecimalMV.Valid xs) (ne : xs ≠ []) : Produces c .DecimalDigits xs :=
  (List.reverse_reverse xs) ▸ manyRev c xs.reverse (by simpa) (by simpa)

def signedDigits (c : Config) (xs : Digits) (h : DecimalMV.Valid (powerDigits xs))
    (ne : powerDigits xs ≠ []) : Produces c .SignedInteger xs := by
  unfold powerDigits at h ne
  split at h
  ·
    exact Produces.rule (.tail _ (.head _)) (by decide)
      (Accept.char 43 (by decide) ((many c h ne).single [.pass .Sep]))
  ·
    exact Produces.rule (.tail _ (.tail _ (.head _))) (by decide)
      (Accept.char 45 (by decide) ((many c h ne).single [.pass .Sep]))
  · have no : xs ≠ [] := by
      intro eq; subst xs; contradiction
    exact Produces.rule (.head _) (by decide) ((many c h no).single [.pass .Sep])

def exponent (c : Config) (xs : Digits) (h : exponentPart xs = true) :
    Accept c [.opt (.call .ExponentPart [.on .Sep])] xs := by
  match xs with
  | [] => exact .skip .done
  | e :: ys =>
    have shape := (present_exp _ _).mp h
    have marker := shape.1
    have mark : Produces c .ExponentIndicator [e] := by
      refine Produces.rule ?_ (by decide) (Accept.char e (by omega) Accept.done)
      change _ ∈ rulesExponentIndicator
      rcases marker with rfl | rfl <;> simp [rulesExponentIndicator]
    have parsed : Produces c .ExponentPart (e::ys) :=
      Produces.rule (.head _) (by decide)
        (mark.cons [] ((signedDigits c ys shape.2.2 shape.2.1).single [.pass .Sep]))
    exact .take (parsed.single [.on .Sep])

def singleInteger (c : Config) (ok : 48 ≤ d ∧ d ≤ 57) :
    Produces c .DecimalIntegerLiteral [d] :=
  Produces.rule (.head _) (by decide) ((decimal_digit c ok).single [])

def integer (c : Config) (first : 49 ≤ d ∧ d ≤ 57) (digits : DecimalMV.Valid ds) :
    Produces c .DecimalIntegerLiteral (d::ds) := by
  if empty : ds = [] then
    subst ds
    exact singleInteger c (by omega)
  else
    have head := nonzero_digit c first
    exact Produces.rule (.tail _ (.head _)) (by decide)
      (head.cons [] (.skip ((many c digits empty).single [.on .Sep])))


def withSuffix (whole : Produces c .DecimalIntegerLiteral w) (xs : Digits)
    (valid : fractionPart xs = true) : Produces c .DecimalLiteral (w ++ xs) := by
  unfold fractionPart at valid
  split at valid
  · rename_i d rest
    have found := Bool.and_eq_true_iff.mp valid
    have digits : DecimalMV.Valid (d :: rest.takeWhile Runtime.JSON.digit) := by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | sub
      · exact (decimalDigit _).mp found.1
      · exact take_digits _ x sub
    have rule : Produces c .DecimalLiteral
        (w ++ 46 :: (d :: rest.takeWhile Runtime.JSON.digit) ++ rest.dropWhile Runtime.JSON.digit) := by
      rw [List.append_assoc]
      exact Produces.rule (.head _) (by decide)
        (whole.cons [] (Accept.char 46 (by decide)
          (.take ((many c digits (by simp)).cons [.on .Sep] (exponent c _ found.2)))))
    simp only [List.append_assoc,List.cons_append,List.takeWhile_append_dropWhile] at rule
    exact rule
  · have h : exponentPart xs = true := valid
    exact Produces.rule (.tail _ (.tail _ (.head _))) (by decide)
      (whole.cons [] (exponent c xs h))

def unsigned (c : Config) (xs : Digits) (h : integral xs = true) :
    Produces c .DecimalLiteral xs := by
  match xs with
  | [] => contradiction
  | d :: rest =>
    if zero : d = 48 then
      subst d
      exact withSuffix (singleInteger c (d := 48) (by decide)) rest h
    else
      rw [integral.eq_3 _ _ zero] at h
      have parsed := Bool.and_eq_true_iff.mp h
      have bound := (decimalDigit d).mp parsed.1
      have int := integer c (d := d) (by omega) (take_digits rest)
      have rule := withSuffix int _ parsed.2
      simp only [List.cons_append,List.takeWhile_append_dropWhile] at rule
      exact rule

def wrap (c : Config) (ts : Stream) {rhs : List Atom}
    (member : Rule.mk [] rhs .always ∈ productions c .DecimalLiteral)
    (sub : Derivation c (productions c) (bindArgs c (bindArgs c (fun _ => false) []) [])
      rhs (ts ++ []) []) (ok : clean sub.forest) :
    { p : Parse c .NumericLiteral [] (ts ++ []) // ordinary (root p) ∧
      ∀ choice, numericValue choice (root p) =
        (decimalNumber choice ((spelling ts).filter (· != 95))).map Value.number } := by
  let env := bindArgs c (fun _ => false) []
  let innerEnv := bindArgs c env []
  let inner := Node.production .DecimalLiteral ts innerEnv sub.forest
  let dec : Derivation c (productions c) env [.call .DecimalLiteral []] (ts ++ []) [] :=
    .call (part:=ts) member (by simp) sub rfl .done
  let p : Parse c .NumericLiteral [] (ts ++ []) :=
    .call (part:=ts) (r:=⟨[],[.call .DecimalLiteral []],.always⟩)
      (.head _) (by simp) dec rfl .done
  have rootEq : root p = .production .NumericLiteral (ts ++ []) env [inner] := by
    rfl
  refine ⟨p,?_,?_⟩ <;> rw [rootEq]
  · have child : ordinary inner := clean_production _ _ _ _ (by decide) ok
    exact clean_production _ _ _ _ (by decide) (clean_cons child (by simp [clean]))
  · intro choice
    change (decimalNumber choice ((spelling ts).filter (· != 95))).bind
      (fun n => some (Value.number n)) = _
    cases decimalNumber choice ((spelling ts).filter (· != 95)) <;> rfl

def number (c : Config) (chunk : Source)
    (form : JSONText.Unsigned (chunk.map Fin.val)) :
    { p : Parse c .NumericLiteral [] (input chunk) //
      ∀ (choice : NumericText.Choice) (strict : Bool) (t : Token),
        literalValue choice strict (.token .NumericLiteral t [root p]) =
          (decimalNumber choice (chunk.map Fin.val)).map Value.number } := by
  obtain ⟨rhs,member,_,child⟩ := unsigned c _ (integral_complete form)
  have text := child (bindArgs c (bindArgs c (fun _ => false) []) []) []
  rw [tokens_input] at text
  obtain ⟨sub,ok⟩ := text
  have made := wrap c (input chunk) member sub ok
  rw [List.append_nil] at made
  obtain ⟨p,standard,value⟩ := made
  refine ⟨p,?_⟩
  intro choice strict t
  have valid : validNumeric strict (root p) = true := by
    simp [validNumeric,standard.1,standard.2]
  specialize value choice
  rw [StringNumeric.spell_input,no_separator form] at value
  simp [literalValue,valid,value,guard]


end Ecma262.Grammar.JSONReader.Numeral
