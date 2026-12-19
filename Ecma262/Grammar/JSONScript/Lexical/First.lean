module

public import Ecma262.Grammar.Lexing

@[expose] public section

namespace Ecma262.Grammar.JSONScript.Lexical

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def separators : List Nat := [9,10,13,32,44,93,125,41,58,91,123,34]
def digits : List Nat := [48,49,50,51,52,53,54,55,56,57]
def marks : List Nat := [40,41,44,45,58,59,91,93,123]
def letters : List Nat := [102,110,116]
def starts : List Nat := [9,10,13,32,34,125] ++ digits ++ marks ++ letters

def family (p : Nat) : NT :=
  if [9,32].contains p then .WhiteSpace else
  if [10,13].contains p then .LineTerminator else
  if p == 34 then .StringLiteral else
  if p == 125 then .RightBracePunctuator else
  if digits.contains p then .NumericLiteral else
  if marks.contains p then .OtherPunctuator else .IdentifierName

/-- Necessary initial code point constraints on the nonterminals competing
for an input element, restricted to the possible JSON token starters.
These are checked below against the generated productions. -/
def restrictions : List (NT × (Nat → Bool)) :=
  let no := fun (_ : Nat) => false
  let digit := digits.contains
  let name := letters.contains
  let punctuation := marks.contains
  [(.WhiteSpace,[9,32].contains),(.LineTerminator,[10,13].contains),
   (.Comment,no),(.MultiLineComment,no),(.SingleLineComment,no),
   (.HashbangComment,no),(.HTMLCloseComment,no),(.RegularExpressionLiteral,no),
   (.DivPunctuator,no),(.RightBracePunctuator,(· == 125)),
   (.PrivateIdentifier,no),(.Template,no),(.NoSubstitutionTemplate,no),(.TemplateHead,no),
   (.Punctuator,punctuation),(.OptionalChainingPunctuator,no),(.OtherPunctuator,punctuation),
   (.IdentifierName,name),(.IdentifierStart,name),(.IdentifierStartChar,name),(.UnicodeIDStart,name),
   (.StringLiteral,(· == 34)),(.NumericLiteral,digit),(.DecimalLiteral,digit),
   (.DecimalBigIntegerLiteral,digit),(.NonDecimalIntegerLiteral,digit),(.LegacyOctalIntegerLiteral,digit),
   (.DecimalIntegerLiteral,digit),(.NonOctalDecimalIntegerLiteral,digit),(.DecimalDigit,digit),
   (.NonZeroDigit,digit),(.BinaryIntegerLiteral,digit),(.OctalIntegerLiteral,digit),(.HexIntegerLiteral,digit)]

def possible (nt : NT) (p : Nat) : Bool :=
  restrictions.all fun (tag,allow) => tag != nt || allow p

def first (p : CodePoint) : List Atom → Bool
  | .chars (n :: _) :: _ => p.val == n
  | .char k :: _ => k.accepts p
  | .call nt _ :: _ => possible nt p.val
  | _ => true

def closure (entry : NT × (Nat → Bool)) : Bool :=
  starts.all fun n => entry.2 n || (productions {} entry.1).all fun r =>
    !first (Fin.ofNat _ n) r.rhs

theorem closed : restrictions.all closure = true := by decide +kernel

theorem close (p : CodePoint) (hp : p.val ∈ starts) (r : Rule)
    (mem : r ∈ productions {} nt) (hit : first p r.rhs) : possible nt p.val := by
  apply List.all_eq_true.mpr
  rintro ⟨tag,allow⟩ h
  by_cases eq : tag = nt
  · subst tag
    have good := List.all_eq_true.mp closed _ h
    have accept := List.all_eq_true.mp good _ hp
    rcases Bool.or_eq_true_iff.mp accept with done | no
    · exact Bool.or_eq_true_iff.mpr (.inr done)
    · have bad := List.all_eq_true.mp no r mem
      have eqp : (Fin.ofNat _ p.val : CodePoint) = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
      rw [eqp,hit] at bad
      contradiction
  · simp [eq]

theorem first_of_derive (p : CodePoint) (hp : p.val ∈ starts)
    (d : Derivation {} (productions {}) env body ts rest) :
    ∀ more, ts = ⟨[p],false,[]⟩ :: more → first p body := by
  induction d with
  | chars eq _ _ =>
    intro more h
    subst_vars
    rename_i ps _ _
    cases ps with
    | nil => rfl
    | cons q qs =>
      change (⟨[q],false,[]⟩ : Token) :: _ = _ at h
      obtain rfl : q = p := by simpa using congrArg (fun t : Token => t.text) (List.cons.inj h).1
      simp [first]
  | char ok _ _ =>
    intro more h
    simp only [List.cons.injEq,Token.mk.injEq] at h
    obtain ⟨⟨eq,_,_⟩,_⟩ := h
    cases eq.1
    exact ok
  | call rule _ _ _ _ ih _ =>
    intro more h
    exact close p hp _ rule (ih more h)
  | _ => intros; rfl

theorem starts_lexical {p : CodePoint} (hp : p.val ∈ starts)
    (h : lexical {} nt (p :: ps) rest) : possible nt p.val := by
  obtain ⟨d⟩ := h
  exact first_of_derive p hp d (input ps) rfl

def leaf : List NT :=
  [.WhiteSpace,.LineTerminator,.Comment,.DivPunctuator,.RightBracePunctuator,
   .HashbangComment,.RegularExpressionLiteral,.IdentifierName,.PrivateIdentifier,
   .OtherPunctuator,.OptionalChainingPunctuator,.NumericLiteral,.StringLiteral,.Template]

theorem exclusive : starts.all (fun n => leaf.all (fun nt =>
    !possible nt n || nt == family n)) := by decide +kernel

theorem unique_leaf {p : CodePoint} (hp : p.val ∈ starts) (mem : nt ∈ leaf)
    (h : lexical {} nt (p :: ps) rest) : lexical {} (family p.val) (p :: ps) rest := by
  have eq := List.all_eq_true.mp (List.all_eq_true.mp exclusive _ hp) nt mem
  simp [starts_lexical hp h] at eq
  exact eq ▸ h

theorem empty_bind : bindArgs {} (fun _ => false) [] = fun _ => false := by
  funext p; simp [bindArgs]

abbrev Match (body : List Atom) (xs ys : Source) :=
  Derives {} (fun _ => false) body (input xs) (input ys)

theorem inspect (h : lexical {} nt xs ys) :
    ∃ r ∈ productions {} nt, Match r.rhs xs ys := by
  obtain ⟨d⟩ := h
  generalize hx : input xs = us at d
  generalize hy : input ys = vs at d
  cases d with
  | call mem _ sub _ next =>
    cases next
    rw [empty_bind] at sub
    exact ⟨_,mem,⟨hx.symm ▸ hy.symm ▸ sub⟩⟩

theorem common_leaf {p : CodePoint} (hp : p.val ∈ starts)
    (h : lexical {} .CommonToken (p::ps) rest) :
    lexical {} (family p.val) (p::ps) rest := by
  obtain ⟨r,mem,d⟩ := inspect h
  change r ∈ rulesCommonToken at mem
  simp only [rulesCommonToken,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact unique_leaf (nt := .IdentifierName) hp (by decide) d
  · exact unique_leaf (nt := .PrivateIdentifier) hp (by decide) d
  · obtain ⟨r,mem,d⟩ := inspect (nt := .Punctuator) (xs := p::ps) (ys := rest) d
    change r ∈ rulesPunctuator at mem
    simp only [rulesPunctuator,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact unique_leaf (nt := .OptionalChainingPunctuator) hp (by decide) d
    · exact unique_leaf (nt := .OtherPunctuator) hp (by decide) d
  · exact unique_leaf (nt := .NumericLiteral) hp (by decide) d
  · exact unique_leaf (nt := .StringLiteral) hp (by decide) d
  · exact unique_leaf (nt := .Template) hp (by decide) d

def goal (initial : Bool) := chooseGoal initial false false

theorem project {p : CodePoint} (initial : Bool) (hp : p.val ∈ starts)
    (h : lexical {} (goal initial).nt (p::ps) rest) :
    lexical {} (family p.val) (p::ps) rest := by
  obtain ⟨r,mem,d⟩ := inspect h
  cases initial
  · change r ∈ rulesInputElementDiv at mem
    simp only [rulesInputElementDiv,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact unique_leaf (nt := .WhiteSpace) hp (by decide) d
    · exact unique_leaf (nt := .LineTerminator) hp (by decide) d
    · exact unique_leaf (nt := .Comment) hp (by decide) d
    · exact common_leaf hp d
    · exact unique_leaf (nt := .DivPunctuator) hp (by decide) d
    · exact unique_leaf (nt := .RightBracePunctuator) hp (by decide) d
  · change r ∈ rulesInputElementHashbangOrRegExp at mem
    simp only [rulesInputElementHashbangOrRegExp,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact unique_leaf (nt := .WhiteSpace) hp (by decide) d
    · exact unique_leaf (nt := .LineTerminator) hp (by decide) d
    · exact unique_leaf (nt := .Comment) hp (by decide) d
    · exact common_leaf hp d
    · exact unique_leaf (nt := .HashbangComment) hp (by decide) d
    · exact unique_leaf (nt := .RegularExpressionLiteral) hp (by decide) d

theorem derive {body : List Atom} (mem : Rule.mk [] body .always ∈ productions {} nt)
    (d : Match body (chunk ++ rest) rest) : lexical {} nt (chunk ++ rest) rest := by
  obtain ⟨d⟩ := d
  have eq : input (chunk ++ rest) = input chunk ++ input rest := List.map_append
  rw [eq] at d
  unfold lexical
  rw [eq]
  refine ⟨.call mem (by simp) ?_ rfl .done⟩
  rw [empty_bind]
  exact d

theorem common (initial : Bool) (h : lexical {} .CommonToken (chunk ++ rest) rest) :
    lexical {} (goal initial).nt (chunk ++ rest) rest :=
  derive (body := [.call .CommonToken []]) (by
    cases initial <;> exact .tail _ (.tail _ (.tail _ (.head _)))) h

def Separated (rest : Source) : Prop :=
  ∃ u more, rest = u :: more ∧ u.val ∈ separators

theorem separator_ok : separators.all (fun p => starts.contains p &&
    !possible .IdentifierStart p && !possible .DecimalDigit p) := by decide +kernel

theorem after_sep (sep : Separated rest) (endPos : Source) :
    ¬lexical {} .IdentifierStart rest endPos ∧ ¬lexical {} .DecimalDigit rest endPos := by
  obtain ⟨p,ps,rfl,hp⟩ := sep
  have ok := List.all_eq_true.mp separator_ok _ hp
  simp at ok
  exact ⟨fun d => Bool.noConfusion ((starts_lexical ok.1.1 d).symm.trans ok.1.2),
    fun d => Bool.noConfusion ((starts_lexical ok.1.1 d).symm.trans ok.2)⟩

def visible (n : Nat) := starts.contains n && ![9,10,13,32].contains n
theorem excluded : starts.all (fun p => !visible p ||
    (!possible .WhiteSpace p && !possible .LineTerminator p && !possible .Comment p &&
     !possible .HashbangComment p && !possible .HTMLCloseComment p)) := by decide +kernel

theorem keep {p : CodePoint} (vis : visible p.val) : ¬trivia {} (p::ps) rest := by
  have hp : p.val ∈ starts := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp vis).1
  have ok := List.all_eq_true.mp excluded _ hp
  simp only [vis,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
  rintro (h|h|h|h|h) <;> have := starts_lexical hp h <;> simp_all only [Bool.true_eq_false]

def Starter (chunk : Source) := ∃ p ps, chunk = p :: ps ∧ p.val ∈ starts

structure Emitted (initial : Bool) (chunk rest : Source) : Prop where
  longest : Longest {} (goal initial) (chunk ++ rest) chunk rest
  token : ¬trivia {} (chunk ++ rest) rest
  starter : Starter chunk

theorem emit_literal {p : CodePoint} {nt : NT} (vis : visible p.val)
    (tag : family p.val = nt)
    (mem : Rule.mk [] [.call nt []] .always ∈ productions {} .CommonToken)
    (h : lexical {} nt ((p::ps) ++ rest) rest)
    (max : ∀ other, lexical {} nt ((p::ps) ++ rest) other → rest.length ≤ other.length)
    (sep : possible .NumericLiteral p.val → Separated rest) :
    Emitted false (p::ps) rest := by
  have hp : p.val ∈ starts := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp vis).1
  refine ⟨⟨rfl,by simp, common false (derive mem h), ?_, ?_⟩,keep vis,⟨_,_,rfl,hp⟩⟩
  · intro other d
    exact max _ (tag ▸ project false hp d)
  · exact fun d => after_sep (sep (starts_lexical hp d))

/-- On these starters the only possibly longer punctuators begin with
minus, and none of them can be followed by a decimal digit. -/
def single (n : Nat) : List Atom → Bool
  | [.char _] | [.chars [_]] => true
  | [.chars (p :: q :: _)] => p != n || (p == 45 && !digits.contains q)
  | _ => false

def singles := [9,10,13,32,125] ++ marks

theorem single_check : singles.all (fun n => starts.contains n && !possible .NumericLiteral n &&
    (productions {} (family n)).all (fun r => single n r.rhs)) := by decide +kernel

def MinusOK (p : CodePoint) (rest : Source) :=
  p.val = 45 → ∃ d more, rest = d::more ∧ d.val ∈ digits

theorem single_bound {p : CodePoint} (shape : single p.val body)
    (minus : MinusOK p rest) (d : Match body (p::rest) other) :
    rest.length ≤ other.length := by
  obtain ⟨d⟩ := d
  generalize eq : input (p :: rest) = ts at d
  generalize eo : input other = us at d
  cases d with
  | char _ next =>
    cases next <;> try contradiction
    have len := congrArg List.length (List.cons.inj eq).2
    rw [← eo] at len
    simp [input] at len
    omega
  | chars h next =>
    subst_vars
    rename_i body _ ps
    cases ps with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      have same : p = q := by simpa using congrArg (fun t : Token => t.text) a
      subst q
      cases qs with
      | nil =>
        cases next <;> try contradiction
        have len := congrArg List.length b
        simp [input] at len
        omega
      | cons k ks =>
        cases body <;> try contradiction
        simp [single] at shape
        obtain ⟨d,more,rfl,hd⟩ := minus shape.1
        have same : d = k := by simpa using congrArg (fun t : Token => t.text) (List.cons.inj b).1
        subst k
        exact (shape.2 hd).elim
  | _ => contradiction

theorem single_longest {p : CodePoint} (initial : Bool)
    (hp : p.val ∈ singles) (minus : MinusOK p rest)
    (lex : lexical {} (goal initial).nt (p::rest) rest) :
    Longest {} (goal initial) (p::rest) [p] rest := by
  have ok := List.all_eq_true.mp single_check _ hp
  simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] at ok
  refine ⟨rfl,by simp,lex,?_,fun d => (Bool.noConfusion ((starts_lexical ok.1.1 d).symm.trans ok.1.2))⟩
  intro other d
  obtain ⟨r,mem,h⟩ := inspect (project initial ok.1.1 d)
  exact single_bound (List.all_eq_true.mp ok.2 r mem) minus h

theorem character {p : CodePoint}
    (mem : Rule.mk [] [.chars [p.val]] .always ∈ productions {} nt) :
    lexical {} nt (p::rest) rest :=
  derive (chunk := [p]) mem ⟨.chars (ps := [p]) (ts := input rest) rfl .done⟩

theorem mark {p : CodePoint} {i : Nat} (valid : i < rulesOtherPunctuator.length)
    (atIndex : rulesOtherPunctuator[i] = ⟨[],[.chars [p.val]],.always⟩)
    (hp : p.val ∈ singles) (vis : visible p.val) (minus : MinusOK p rest)
    (initial : Bool) : Emitted initial [p] rest := by
  have mem := List.getElem_mem valid
  rw [atIndex] at mem
  have recognized : lexical {} .OtherPunctuator (p :: rest) rest := character mem
  have punct : lexical {} .Punctuator (p :: rest) rest :=
    derive (chunk := [p]) (body := [.call .OtherPunctuator []]) (.tail _ (.head _)) recognized
  have commonTok : lexical {} .CommonToken (p :: rest) rest :=
    derive (chunk := [p]) (body := [.call .Punctuator []]) (.tail _ (.tail _ (.head _))) punct
  exact ⟨single_longest initial hp minus (common (chunk := [p]) initial commonTok), keep vis,
    ⟨p,[],rfl,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp vis).1⟩⟩

theorem right_brace (rest : Source) : Emitted false [125] rest := by
  have h : lexical {} .RightBracePunctuator (125::rest) rest :=
    character (p := 125) (.head _)
  refine ⟨single_longest (p := 125) false (by decide) (by intro h; contradiction) ?_,
    keep (p := 125) (by decide),⟨125,[],rfl,by decide⟩⟩
  exact derive (chunk := [125]) (body := [.call .RightBracePunctuator []])
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) h

theorem whitespace {p : CodePoint} (hp : p.val ∈ [9,10,13,32]) (rest : Source) :
    Longest {} (goal false) (p::rest) [p] rest ∧ trivia {} (p::rest) rest := by
  have hs : p.val ∈ singles := by simp [singles]; simp at hp; grind
  have minus : MinusOK p rest := by intro eq; rw [eq] at hp; contradiction
  have white (h : lexical {} .WhiteSpace (p::rest) rest) :
      Longest {} (goal false) (p::rest) [p] rest ∧ trivia {} (p::rest) rest :=
    ⟨single_longest false hs minus
      (derive (chunk := [p]) (body := [.call .WhiteSpace []]) (.head _) h),.inl h⟩
  have line (h : lexical {} .LineTerminator (p::rest) rest) :
      Longest {} (goal false) (p::rest) [p] rest ∧ trivia {} (p::rest) rest :=
    ⟨single_longest false hs minus
      (derive (chunk := [p]) (body := [.call .LineTerminator []]) (.tail _ (.head _)) h),
      .inr (.inl h)⟩
  simp at hp
  rcases hp with eq | eq | eq | eq
  · apply white
    apply character
    rw [eq]
    exact .head _
  · apply line
    apply character
    rw [eq]
    exact .head _
  · apply line
    apply character
    rw [eq]
    exact .tail _ (.head _)
  · have e : p = 32 := Fin.ext eq
    subst p
    exact white (derive (chunk := [32]) (body := [.char .space])
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ⟨.char (p := 32) rfl .done⟩)


/-- A JSON-only suffix scan. Alongside the division-goal witnesses
retain a checked starter for *each* input element. This lets us vary
goals according to the surrounding syntax instead of guessing them. -/
inductive Trail : Source → Source → Stream → Prop where
  | done : Trail [] [] []
  | discard (first : Starter chunk)
      (step : Longest {} .div (chunk ++ rest) chunk rest)
      (skip : trivia {} (chunk ++ rest) rest)
      (next : Trail (pending ++ chunk) rest tokens) :
      Trail pending (chunk ++ rest) tokens
  | emit (step : Emitted false chunk rest)
      (next : Trail [] rest tokens) :
      Trail pending (chunk ++ rest) (⟨chunk,containsLT pending,pending⟩ :: tokens)

theorem Trail.scan (h : Trail pending src ts) :
    ∃ gs, Scan {} false pending gs src ts := by
  induction h with
  | done => exact ⟨[],.endOfInput⟩
  | discard first step skip next ih =>
    obtain ⟨gs,rest⟩ := ih
    exact ⟨(false,false)::gs,.discard step skip rest⟩
  | emit step next ih =>
    obtain ⟨gs,rest⟩ := ih
    exact ⟨(false,false)::gs,.emit step.longest step.token rest⟩

theorem Trail.reconstruct (h : Trail pending src ts) : rawTokens ts = pending ++ src := by
  induction h with
  | done => rfl
  | discard _ _ _ _ ih => rw [ih,List.append_assoc]
  | emit _ _ ih =>
    simp only [List.nil_append] at ih
    simp [rawTokens] at ih ⊢
    rw [ih]

end Ecma262.Grammar.JSONScript.Lexical
