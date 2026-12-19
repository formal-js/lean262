module

public import Ecma262.Grammar.JSONText
public import Ecma262.Grammar.StringNumeric.Grammar

@[expose] public section

namespace Ecma262.Grammar.JSONScript
open NumericText
namespace Numeric

/-- The complete reachable set for NumericLiteral, including nondecimal,
separator, BigInt and legacy alternatives. This set is checked against
the generated productions below. -/
def reachable : List NT :=
  [.NumericLiteralSeparator,.NumericLiteral,.DecimalBigIntegerLiteral,
   .NonDecimalIntegerLiteral,.BigIntLiteralSuffix,.DecimalLiteral,.DecimalIntegerLiteral,
   .DecimalDigits,.DecimalDigit,.NonZeroDigit,.ExponentPart,.ExponentIndicator,
   .SignedInteger,.BinaryIntegerLiteral,.BinaryDigits,.BinaryDigit,
   .OctalIntegerLiteral,.OctalDigits,.LegacyOctalIntegerLiteral,
   .NonOctalDecimalIntegerLiteral,.LegacyOctalLikeDecimalDigits,.OctalDigit,
   .NonOctalDigit,.HexIntegerLiteral,.HexDigits,.HexDigit]

def allowed (d : Nat) : Bool :=
  d == 43 || d == 45 || d == 46 || decide (48 ≤ d ∧ d ≤ 57) ||
    decide (65 ≤ d ∧ d ≤ 90) || d == 95 || decide (97 ≤ d ∧ d ≤ 122)

def permitted : Atom → Bool
  | .chars ds => ds.all allowed
  | .opt a => permitted a
  | .call nt _ => reachable.contains nt
  | _ => false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem closed (c : Config) (nt : NT) (ok : reachable.contains nt) :
    (productions c nt).all (fun r => r.rhs.all permitted) = true := by
  simp [reachable] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | contradiction

theorem safe {c : Config} (d : Derivation c (productions c) env atoms start finish)
    (good : atoms.all permitted) :
    ∃ ds, spelling start = ds ++ spelling finish ∧ ds.all allowed = true := by
  induction d with
  | done => exact ⟨[],rfl,rfl⟩
  | word | char | noLT | look | token => simp [permitted] at good
  | skip _ ih =>
    have tail := (Bool.and_eq_true _ _).mp good
    exact ih tail.2
  | take _ ih =>
    exact ih good
  | chars eq _ ih =>
    simp only [List.all_cons,Bool.and_eq_true,permitted] at good
    obtain ⟨ds,h,ok⟩ := ih good.2
    refine ⟨_ ++ ds,?_,List.all_append.trans (by rw [good.1,ok]; rfl)⟩
    rw [show ∀ a b, spelling (a ++ b) = spelling a ++ spelling b by
      intros; simp [spelling],StringNumeric.spell_input,eq,h,List.append_assoc]
  | call rule _ _ _ _ sub next =>
    simp only [List.all_cons,Bool.and_eq_true,permitted] at good
    obtain ⟨pre,first,ok⟩ := sub (List.all_eq_true.mp (closed c _ good.1) _ rule)
    obtain ⟨post,last,ok'⟩ := next good.2
    exact ⟨pre ++ post,by rw [first,last,List.append_assoc],by simp [ok,ok']⟩

theorem maximal (c : Config) (chunk rest : Source)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ [9,10,13,32,44,93,125,41,58,91,123,34])
    (other : Source) (lex : lexical c .NumericLiteral (chunk ++ rest) other) :
    rest.length ≤ other.length := by
  obtain ⟨d⟩ := lex
  obtain ⟨ds,spell,good⟩ := safe d (by decide)
  rw [StringNumeric.spell_input,StringNumeric.spell_input,List.map_append] at spell
  rcases List.append_eq_append_iff.mp spell with ⟨more,eq,suffix⟩ | ⟨more,eq,suffix⟩
  · cases more with
    | nil => simpa using Nat.le_of_eq (congrArg List.length suffix)
    | cons x xs =>
      obtain ⟨u,us,rfl,h⟩ := sep
      have hd := (List.cons.inj suffix).1
      have bad : allowed u.val = true := by
        apply List.all_eq_true.mp good
        simp [eq,hd]
      simp [allowed] at bad
      simp at h
      omega
  · have h := congrArg List.length suffix
    simp only [List.length_map,List.length_append] at h
    omega

/-- Construct only standard decimal derivations. Even under a grammar
configuration admitting legacy literals the chosen tree passes strict
mode's two exclusion tests. -/
def ordinary (node : Node) : Prop :=
  node.contains .LegacyOctalIntegerLiteral = false ∧
  node.contains .NonOctalDecimalIntegerLiteral = false

def clean (ns : List Node) := ∀ n ∈ ns, ordinary n

theorem clean_cons (first : ordinary node) (rest : clean ns) : clean (node :: ns) := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl | tail
  · exact first
  · exact rest n tail

theorem clean_children (nt : NT) (ns : List Node)
    (ok : ∀ n ∈ ns, n.contains nt = false) :
    (Node.foldChildren (fun n below => n.symbol == some nt || below.any id) ns).any id = false := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have tail := ih (fun a ha => ok a (by simp [ha]))
    have head := ok n (by simp)
    unfold Node.contains at head
    simp [Node.foldChildren,head,tail]

theorem clean_production (nt : NT) (ts : Stream) (env : Env) (ns : List Node)
    (standard : nt ≠ .LegacyOctalIntegerLiteral ∧ nt ≠ .NonOctalDecimalIntegerLiteral)
    (ok : clean ns) : ordinary (.production nt ts env ns) := by
  have left := clean_children .LegacyOctalIntegerLiteral ns (fun n h => (ok n h).1)
  have right := clean_children .NonOctalDecimalIntegerLiteral ns (fun n h => (ok n h).2)
  simp only [ordinary,Node.contains,Node.fold,left,right]; simp [Node.symbol,standard]

open StringNumeric (point tokens tokens_append)

def Accept (c : Config) (atoms : List Atom) (xs : List Nat) :=
  ∀ env rest, ∃ d : Derivation c (productions c) env atoms (tokens xs ++ rest) rest, clean d.forest

def Produces (c : Config) (nt : NT) (xs : List Nat) :=
  ∃ rhs, Rule.mk [] rhs .always ∈ productions c nt ∧
    (nt ≠ .LegacyOctalIntegerLiteral ∧ nt ≠ .NonOctalDecimalIntegerLiteral) ∧ Accept c rhs xs

theorem Accept.done : Accept c [] [] := fun _ _ => ⟨.done,by simp [clean,Derivation.forest]⟩

theorem Accept.skip (tail : Accept c rest xs) : Accept c (.opt a :: rest) xs := by
  intro env ts
  obtain ⟨d,h⟩ := tail env ts
  exact ⟨.skip d,h⟩

theorem Accept.take (tail : Accept c (a :: rest) xs) : Accept c (.opt a :: rest) xs := by
  intro env ts
  obtain ⟨d,h⟩ := tail env ts
  exact ⟨.take d,h⟩

theorem Accept.char (x : Nat) (bound : x < 1114112) (tail : Accept c rest xs) :
    Accept c (.chars [x] :: rest) (x::xs) := by
  intro env ts
  obtain ⟨d,h⟩ := tail env ts
  have eq : [point x].map Fin.val = [x] := by simp [point,Nat.mod_eq_of_lt bound]
  exact ⟨.chars (ps:=[point x]) (ts:=tokens xs ++ ts) eq d,clean_cons (node:=.terminal (input [point x])) ⟨rfl,rfl⟩ h⟩

theorem Produces.cons (head : Produces c nt xs) (args : List Argument) (tail : Accept c rest ys) :
    Accept c (.call nt args :: rest) (xs ++ ys) := by
  obtain ⟨rhs,h,standard,child⟩ := head
  intro env ts
  rw [tokens_append,List.append_assoc]
  obtain ⟨next,hn⟩ := tail env ts
  obtain ⟨sub,hs⟩ := child (bindArgs c env args) (tokens ys ++ ts)
  refine ⟨.call (part:=tokens xs) h (by simp) sub rfl next,?_⟩
  simp only [Derivation.forest]
  exact clean_cons (clean_production nt _ _ _ standard hs) hn

theorem Produces.single (head : Produces c nt xs) (args : List Argument) :
    Accept c [.call nt args] xs := by
  simpa using head.cons args Accept.done

theorem Produces.rule {rhs : List Atom} (member : Rule.mk [] rhs .always ∈ productions c nt)
    (standard : nt ≠ .LegacyOctalIntegerLiteral ∧ nt ≠ .NonOctalDecimalIntegerLiteral)
    (accept : Accept c rhs xs) : Produces c nt xs := ⟨_,member,standard,accept⟩

theorem decimal_digit (c : Config) (h : 48 ≤ x ∧ x ≤ 57) : Produces c .DecimalDigit [x] := by
  refine Produces.rule ?_ (by decide) (Accept.char x (by omega) Accept.done)
  change _ ∈ rulesDecimalDigit
  simp [rulesDecimalDigit]
  omega

theorem nonzero_digit (c : Config) (h : 49 ≤ x ∧ x ≤ 57) : Produces c .NonZeroDigit [x] := by
  refine Produces.rule ?_ (by decide) (Accept.char x (by omega) Accept.done)
  change _ ∈ rulesNonZeroDigit
  simp [rulesNonZeroDigit]
  omega

theorem many (c : Config) (h : DecimalMV.Valid xs) (ne : xs ≠ []) :
    Produces c .DecimalDigits xs := by
  rw [← List.reverse_reverse xs] at ne h ⊢
  generalize xs.reverse = ys at *
  induction ys with
  | nil => contradiction
  | cons x ys ih =>
    rw [List.reverse_cons] at ne h ⊢
    generalize ys.reverse = zs at *
    have one := decimal_digit c (h x (by simp))
    by_cases empty : zs = []
    · subst zs
      exact Produces.rule (.head _) (by decide) (one.single [])
    · have earlier := ih (fun d hd => h d (by simp [hd])) empty
      exact Produces.rule (.tail _ (.head _)) (by decide)
        (earlier.cons [.pass .Sep] (one.single []))

theorem signedDigits (c : Config) (h : JSONText.SignedDigits xs) :
    Produces c .SignedInteger xs := by
  cases h with
  | plain valid ne =>
    exact Produces.rule (.head _) (by decide) ((many c valid ne).single [.pass .Sep])
  | plus valid ne =>
    exact Produces.rule (.tail _ (.head _)) (by decide)
      (Accept.char 43 (by decide) ((many c valid ne).single [.pass .Sep]))
  | minus valid ne =>
    exact Produces.rule (.tail _ (.tail _ (.head _))) (by decide)
      (Accept.char 45 (by decide) ((many c valid ne).single [.pass .Sep]))

theorem exponent (c : Config) (h : JSONText.Exp xs) :
    Accept c [.opt (.call .ExponentPart [.on .Sep])] xs := by
  cases h with
  | absent => exact .skip .done
  | @present e ys marker power =>
    have mark : Produces c .ExponentIndicator [e] := by
      refine Produces.rule ?_ (by decide) (Accept.char e (by omega) Accept.done)
      change _ ∈ rulesExponentIndicator
      rcases marker with rfl | rfl <;> simp [rulesExponentIndicator]
    have parsed : Produces c .ExponentPart (e::ys) :=
      Produces.rule (.head _) (by decide)
        (mark.cons [] ((signedDigits c power).single [.pass .Sep]))
    exact .take (parsed.single [.on .Sep])

theorem singleInteger (c : Config) (ok : 48 ≤ d ∧ d ≤ 57) :
    Produces c .DecimalIntegerLiteral [d] :=
  Produces.rule (.head _) (by decide) ((decimal_digit c ok).single [])

theorem integer (c : Config) (first : 49 ≤ d ∧ d ≤ 57) (digits : DecimalMV.Valid ds) :
    Produces c .DecimalIntegerLiteral (d::ds) := by
  by_cases empty : ds = []
  · subst ds
    exact singleInteger c (by omega)
  have head := nonzero_digit c first
  exact Produces.rule (.tail _ (.head _)) (by decide)
    (head.cons [] (.skip ((many c digits empty).single [.on .Sep])))

theorem withSuffix (whole : Produces c .DecimalIntegerLiteral w) (tail : JSONText.Suffix xs) :
    Produces c .DecimalLiteral (w ++ xs) := by
  cases tail with
  | whole exp =>
    exact Produces.rule (.tail _ (.tail _ (.head _))) (by decide)
      (whole.cons [] (exponent c exp))
  | point valid ne exp =>
    exact Produces.rule (.head _) (by decide)
      (whole.cons [] (Accept.char 46 (by decide)
        (.take ((many c valid ne).cons [.on .Sep] (exponent c exp)))))

theorem unsigned (c : Config) (h : JSONText.Unsigned xs) : Produces c .DecimalLiteral xs := by
  cases h with
  | zero tail => exact withSuffix (singleInteger c (d:=48) (by decide)) tail
  | positive first digits tail => exact withSuffix (integer c first digits) tail

theorem tokens_input (chunk : Source) : tokens (chunk.map Fin.val) = input chunk := by
  unfold tokens
  rw [List.map_map,show point ∘ (Fin.val : CodePoint → Nat) = id from by
    funext p; exact Fin.ext (Nat.mod_eq_of_lt p.isLt),List.map_id]

theorem recognizes (c : Config) (chunk : Source) (form : JSONText.Unsigned (chunk.map Fin.val))
    (rest : Source) : lexical c .NumericLiteral (chunk ++ rest) rest := by
  have base := (unsigned c form).single []
  have main : Produces c .NumericLiteral (chunk.map Fin.val) :=
    Produces.rule (.head _) (by decide) base
  obtain ⟨d,_⟩ := main.single [] (fun _ => false) (input rest)
  rw [tokens_input] at d
  have eq : input (chunk ++ rest) = input chunk ++ input rest := by simp [input]
  unfold lexical
  rw [eq]
  exact ⟨d⟩

end Numeric

/-- NumericLiteral recognition both as a lexical token and as a
standalone lexical parse. A JSON delimiter or the closing parenthesis
of the ParseJSON wrapper prevents any longer numeric match. -/
theorem number_token_config (c : Config) (chunk : Source)
    (form : JSONText.Unsigned (chunk.map Fin.val)) (rest : Source)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ [9,10,13,32,44,93,125,41,58,91,123,34]) :
    Nonempty (Parse c .NumericLiteral [] (input chunk)) ∧
    lexical c .NumericLiteral (chunk ++ rest) rest ∧
    ∀ other, lexical c .NumericLiteral (chunk ++ rest) other → rest.length ≤ other.length := by
  refine ⟨?_,Numeric.recognizes c chunk form rest,Numeric.maximal c chunk rest sep⟩
  have h := Numeric.recognizes c chunk form []
  rw [List.append_nil] at h
  exact h

theorem number_token (chunk : Source) (form : JSONText.Unsigned (chunk.map Fin.val))
    (rest : Source)
    (sep : ∃ u more, rest = u::more ∧ u.val ∈ [9,10,13,32,44,93,125,41,58,91,123,34]) :
    Nonempty (Parse {} .NumericLiteral [] (input chunk)) ∧
    lexical {} .NumericLiteral (chunk ++ rest) rest ∧
    ∀ other, lexical {} .NumericLiteral (chunk ++ rest) other → rest.length ≤ other.length :=
  number_token_config {} chunk form rest sep

namespace Numeric


theorem wrap (c : Config) (ts : Stream) {rhs : List Atom}
    (member : Rule.mk [] rhs .always ∈ productions c .DecimalLiteral)
    (sub : Derivation c (productions c) (bindArgs c (bindArgs c (fun _ => false) []) [])
      rhs (ts ++ []) []) (ok : clean sub.forest) :
    ∃ p : Parse c .NumericLiteral [] (ts ++ []), ordinary (root p) ∧
      ∀ choice, numericValue choice (root p) =
        (decimalNumber choice ((spelling ts).filter (· != 95))).map Value.number := by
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

theorem no_separator (form : JSONText.Unsigned xs) : xs.filter (· != 95) = xs := by
  apply List.filter_eq_self.mpr
  intro d hd
  have h := (JSONText.NumberSyntax.positive form).clear d hd
  simp at h
  simp
  omega

end Numeric

theorem unsigned_number (c : Config) (chunk : Source)
    (form : JSONText.Unsigned (chunk.map Fin.val)) :
    ∃ p : Parse c .NumericLiteral [] (input chunk),
      ∀ (choice : NumericText.Choice) (strict : Bool) (t : Token),
        literalValue choice strict (.token .NumericLiteral t [root p]) =
          (decimalNumber choice (chunk.map Fin.val)).map Value.number := by
  obtain ⟨rhs,member,_,child⟩ := Numeric.unsigned c form
  have text := child (bindArgs c (bindArgs c (fun _ => false) []) []) []
  rw [Numeric.tokens_input] at text
  obtain ⟨sub,ok⟩ := text
  have made := Numeric.wrap c (input chunk) member sub ok
  rw [List.append_nil] at made
  obtain ⟨p,standard,value⟩ := made
  refine ⟨p,?_⟩
  intro choice strict t
  have valid : validNumeric strict (root p) = true := by
    simp [validNumeric,standard.1,standard.2]
  specialize value choice
  rw [StringNumeric.spell_input,Numeric.no_separator form] at value
  simp [literalValue,valid,value,guard]

theorem unsigned_sign (form : JSONText.Unsigned xs) : sign xs = (false,xs) := by
  obtain ⟨d,ds,rfl,first⟩ := form.head
  unfold sign
  split <;> first | rfl | (simp_all only [List.cons.injEq]; omega)

/-- The source-level minus is a unary operation performed *after* the
single RoundMVResult choice, including for a coefficient with more than
20 significant digits. This preserves negative zero and signed overflow. -/
theorem negative_number (choice : Choice) (form : JSONText.Unsigned xs) :
    decimalNumber choice (45::xs) = (decimalNumber choice xs).map Number.unaryMinus := by
  have pos := unsigned_sign form
  have neg : sign (45::xs) = (true,xs) := rfl
  obtain ⟨w,tail,rfl,whole,ne,ending⟩ := form.parts
  obtain ⟨f,dot,es,n,eq,frac,nodot,exp⟩ := ending.parts w
  rw [eq] at pos neg ⊢
  have digits : w ++ f ≠ [] := by simp [ne]
  rw [StringNumeric.decimal_scanner choice whole frac nodot digits exp neg,
    StringNumeric.decimal_scanner choice whole frac nodot digits exp pos]
  rfl

theorem signed_number (c : Config) (chunk : Source) (form : JSONText.Unsigned (chunk.map Fin.val))
    (choice : Choice) (negative : Bool) (n : Number)
    (value : decimalNumber choice ((if negative then [45] else []) ++ chunk.map Fin.val) = some n) :
    ∃ p : Parse c .NumericLiteral [] (input chunk), ∃ x : Number,
      (∀ (strict : Bool) (t : Token), literalValue choice strict (.token .NumericLiteral t [root p]) =
        some (.number x)) ∧ (if negative then x.unaryMinus else x) = n := by
  obtain ⟨p,ok⟩ := unsigned_number c chunk form
  obtain ⟨x,read⟩ := (JSONText.NumberSyntax.positive form).decimal choice
  refine ⟨p,x,fun strict t => ?_,?_⟩
  · rw [ok,read]; rfl
  · cases negative with
    | false => exact Option.some.inj (read.symm.trans value)
    | true =>
      change decimalNumber choice (45 :: chunk.map Fin.val) = some n at value
      rw [negative_number choice form,read] at value
      exact Option.some.inj value

theorem unit_source (us : Units) :
    (us.map UTF16.single).flatMap UTF16.encode = us ∧
    (us.map UTF16.single).map Fin.val = us.map Fin.val := by
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    simp only [List.map_cons,List.flatMap_cons,UTF16.encode_single,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

/-- A JSON numeric atom, with its source kept in UTF-16, yields one
ECMAScript literal or a minus followed by one literal. -/
theorem number_piece (c : Config) (choice : Choice) (s : JSString)
    (form : JSONText.NumberSyntax (s.val.map Fin.val))
    (value : decimalNumber choice (s.val.map Fin.val) = some n) :
    ∃ (negative : Bool) (chunk : Source), JSONText.Unsigned (chunk.map Fin.val) ∧
      (if negative then [45] else []) ++ chunk.flatMap UTF16.encode = s.val ∧
      ∃ p : Parse c .NumericLiteral [] (input chunk), ∃ x : Number,
        (∀ (strict : Bool) (t : Token),
          literalValue choice strict (.token .NumericLiteral t [root p]) = some (.number x)) ∧
        (if negative then x.unaryMinus else x) = n := by
  generalize s.val = us at *
  generalize code : us.map Fin.val = xs at form value
  cases form with
  | positive body =>
    have eq := (unit_source us).2.trans code
    have ok : JSONText.Unsigned ((us.map UTF16.single).map Fin.val) := by rwa [eq]
    exact ⟨false,_,ok,(unit_source us).1,signed_number c _ ok choice false n (by simpa [eq])⟩
  | negative body =>
    cases us with
    | nil => contradiction
    | cons u us =>
      obtain ⟨head,tail⟩ := List.cons.inj code
      have same : u = 45 := Fin.ext head
      subst u
      have eq := (unit_source us).2.trans tail
      have ok : JSONText.Unsigned ((us.map UTF16.single).map Fin.val) := by rwa [eq]
      exact ⟨true,_,ok,by simp [(unit_source us).1],
        signed_number c _ ok choice true n (by simpa [eq])⟩


namespace Numeric

/-- A first-position closure, separate from the complete character set.
The minus allowed in an exponent cannot start any NumericLiteral. -/
def firstSymbols : List NT :=
  [.NumericLiteral,.DecimalBigIntegerLiteral,.NonDecimalIntegerLiteral,.DecimalLiteral,
    .DecimalIntegerLiteral,.DecimalDigit,.NonZeroDigit,.BinaryIntegerLiteral,
    .OctalIntegerLiteral,.LegacyOctalIntegerLiteral,.NonOctalDecimalIntegerLiteral,
    .HexIntegerLiteral]

def begins : List Atom → Bool
  | .call nt _ :: _ => firstSymbols.contains nt
  | .chars (x::_) :: _ => x != 45
  | _ => false

theorem first_closed (c : Config) (nt : NT) (ok : firstSymbols.contains nt) :
    (productions c nt).all (fun r => begins r.rhs) = true := by
  simp [firstSymbols] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem not_minus {c : Config} (d : Derivation c (productions c) env atoms start finish)
    (good : begins atoms) : ∃ x rest, spelling start = x :: rest ∧ x ≠ 45 := by
  induction d with
  | done | word | char | noLT | look | token | skip | take => contradiction
  | call rule _ _ _ _ sub _ =>
    exact sub (List.all_eq_true.mp (first_closed c _ good) _ rule)
  | chars eq _ _ =>
    rw [show ∀ a b, spelling (a ++ b) = spelling a ++ spelling b by
      intros; simp [spelling],StringNumeric.spell_input,eq]
    rename_i text _ _ _ _ _ _ _
    cases text with
    | nil => contradiction
    | cons x xs => exact ⟨_,_,rfl,by simpa [begins] using good⟩

theorem clear_encoding (ps : Source)
    (ok : JSONText.Clear ((ps.flatMap UTF16.encode).map Fin.val)) :
    (ps.flatMap UTF16.encode).map Fin.val = ps.map Fin.val := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.map_append] at ok ⊢
    have tail := ih (fun x hx => ok x (List.mem_append_right _ hx))
    rw [tail,UTF16.encode]
    split
    · rfl
    next large =>
      have bad := ok (55296 + (p.val - 65536) / 1024) (by simp [UTF16.encode,large])
      simp at bad
      omega

end Numeric

theorem positive_literal (c : Config) (choice : Choice) (num : Token) (source : JSString)
    (form : JSONText.NumberSyntax (source.val.map Fin.val))
    (value : decimalNumber choice (source.val.map Fin.val) = some n)
    (spell : num.text.flatMap UTF16.encode = source.val)
    (parsed : Nonempty (Parse c .NumericLiteral [] (input num.text))) :
    ∃ p : Parse c .NumericLiteral [] (input num.text),
      literalValue choice false (.token .NumericLiteral num [root p]) = some (.number n) := by
  obtain ⟨p⟩ := parsed
  obtain ⟨x,rest,head,notMinus⟩ := Numeric.not_minus p (by decide)
  rw [StringNumeric.spell_input] at head
  rw [← spell] at form value
  have eq := Numeric.clear_encoding num.text form.clear
  rw [eq] at form value
  have ok : JSONText.Unsigned (num.text.map Fin.val) := by
    rw [head] at form ⊢
    cases form with
    | positive h => exact h
    | negative h => contradiction
  obtain ⟨witness,computed⟩ := unsigned_number c num.text ok
  exact ⟨witness,by rw [computed,value]; rfl⟩

theorem negative_literal (c : Config) (choice : Choice) (num : Token) (source : JSString)
    (form : JSONText.NumberSyntax (source.val.map Fin.val))
    (value : decimalNumber choice (source.val.map Fin.val) = some n)
    (spell : 45 :: num.text.flatMap UTF16.encode = source.val) :
    ∃ p : Parse c .NumericLiteral [] (input num.text), ∃ x : Number,
      literalValue choice false (.token .NumericLiteral num [root p]) = some (.number x) ∧
        x.unaryMinus = n := by
  rw [← spell,List.map_cons] at form value
  change JSONText.NumberSyntax (45 :: _) at form
  have ok : JSONText.Unsigned ((num.text.flatMap UTF16.encode).map Fin.val) := by
    generalize (num.text.flatMap UTF16.encode).map Fin.val = xs at *
    cases form with
    | positive body =>
      obtain ⟨d,ds,h,first⟩ := body.head
      have := (List.cons.inj h).1
      omega
    | negative body => exact body
  have eq := Numeric.clear_encoding num.text ok.clear
  rw [eq] at ok value
  obtain ⟨p,x,read,minus⟩ := signed_number c num.text ok choice true n value
  exact ⟨p,x,read false num,minus⟩

end Ecma262.Grammar.JSONScript
