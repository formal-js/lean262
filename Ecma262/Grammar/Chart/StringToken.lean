module

public import Ecma262.Grammar.Chart.Requests

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Chart.StringToken

/-!
A positive witness for an entire StringLiteral token. The chart normally asks
for all lexical endpoints and discards every incomplete result at the token
boundary. Right-recursive StringCharacters has one endpoint per prefix, even
though only the prefix immediately followed by the closing quote can help.

Build the actual derivation backwards from that quote instead. No failure
here is a negative answer. Unsupported escapes and malformed tokens still
go through ordinary chart search.
-/

private def quote (double : Bool) : CodePoint := if double then 34 else 39
private def charNT (double : Bool) : NT :=
  if double then .DoubleStringCharacter else .SingleStringCharacter
private def charsNT (double : Bool) : NT :=
  if double then .DoubleStringCharacters else .SingleStringCharacters
private def more (double : Bool) : Atom := .opt (.call (charsNT double) [])
private def outside (double : Bool) : Condition :=
  .exclude [[(quote double).val],[92],[10],[13],[8232],[8233]]

private theorem body_rule (c : Config) (b : Bool) :
    ⟨[],[.call (charNT b) [],more b],.always⟩ ∈ productions c (charsNT b) := by
  cases b <;> exact .head _

private theorem char_rule (c : Config) (b : Bool) :
    ⟨[],[.call .SourceCharacter []],outside b⟩ ∈ productions c (charNT b) := by
  cases b <;> exact .head _

private theorem literal_rule (c : Config) (b : Bool) :
    ⟨[],[.chars [(quote b).val],more b,.chars [(quote b).val]],.always⟩ ∈
      productions c .StringLiteral := by
  cases b
  · exact .tail _ (.head _)
  · exact .head _

private theorem source_rule (c : Config) :
    ⟨[],[.char .any],.always⟩ ∈ productions c .SourceCharacter := .head _

/-! ## Constructing escape derivations

Only the escape itself is interpreted here. Lookahead must retain the rest
of the actual string so that, for instance, a zero before a decimal digit
cannot use the plain null-character production. Matching consumes only
the prefix of interest, without recomputing the length of that rest. -/

private abbrev zero : Env := fun _ => false
private abbrev cp (p : CodePoint) : Token := ⟨[p],false,[]⟩

private structure Segment (c : Config) (ρ : Env) (body : List Atom) (src : Stream) where
  part : Stream
  rest : Stream
  split : src = part ++ rest
  read : D c ρ body src rest

@[noinline] private def testLook (ts : Stream) (a : List Look) := ahead a ts

private abbrev Find (c : Config) := (q : Query) → Option (Reply c q)

variable {c : Config}

/-- A positive interpreter for the four atom forms of the escape grammar.
The witnesses retain the full input and exact residual stream at each call. -/
private def walk (find : Find c) (ρ : Env) :
    (body : List Atom) → (src : Stream) → Option (Segment c ρ body src)
  | [], ts => some ⟨[],ts,rfl,.done⟩
  | .char k :: body, ⟨[p],false,[]⟩ :: ts => do
    if h : k.accepts p then
      let tail ← walk find ρ body ts
      return ⟨cp p :: tail.part,tail.rest,congrArg (List.cons _) tail.split,
        .char h tail.read⟩
    else none
  | .chars text :: body, ts => do
    let short := ts.take text.length
    let ps := (short.map Token.text).flatten
    if h : ps.map Fin.val = text ∧ short = input ps then
      let more := ts.drop text.length
      let tail ← walk find ρ body more
      have cut : ts = input ps ++ more :=
        h.2 ▸ (show ts = short ++ more from (List.take_append_drop _ _).symm)
      return ⟨input ps ++ tail.part,tail.rest,
        cut.trans (by rw [List.append_assoc,←tail.split]),
        Eq.mp (congrArg (fun src => D c ρ (.chars text :: body) src tail.rest) cut.symm)
          (.chars h.1 tail.read)⟩
    else none
  | .look b alts :: body, ts => do
    if h : alts.any (testLook ts) = b then
      let tail ← walk find ρ body ts
      return ⟨tail.part,tail.rest,tail.split,.look h tail.read⟩
    else none
  | .call nt args :: body, ts => do
    let first ← find ⟨nt,bindArgs c ρ args,ts⟩
    let tail ← walk find ρ body first.rest
    return ⟨first.part ++ tail.part,tail.rest,
      first.split.trans (by rw [List.append_assoc,←tail.split]),first.prepend tail.read⟩
  | _, _ => none

private def rows (find : Find c) (q : Query) : Option (Reply c q) :=
  (productions c q.nt).attach.findSome? fun ⟨r,mem⟩ => do
    if ready : ∀ pair ∈ r.conditions, q.env pair.1 = pair.2 then
      let s ← walk find q.env r.rhs q.src
      if ok : r.check.holds c (spelling s.part) then
        return ⟨s.part,s.rest,s.split,r,mem,fun a b h => ready (a,b) h,
          Eq.mp (congrArg (fun ts => D c q.env r.rhs ts s.rest) s.split) s.read,ok⟩
      else none
    else none

/-- The only productive recursion reachable from an escape is HexDigits.
With separators disabled by CodePoint this has a single one-digit base
rule and a single recursive extension rule. -/
private theorem hex_base (c : Config) :
    ⟨[],[.call .HexDigit []],.always⟩ ∈ productions c .HexDigits := .head _

private theorem hex_step (c : Config) :
    ⟨[],[.call .HexDigits [.pass .Sep],.call .HexDigit []],.always⟩ ∈
      productions c .HexDigits := .tail _ (.head _)

variable {src : Stream}

private def firstHex (ρ : Env) (a : Reply c ⟨.HexDigit,zero,src⟩) :
    Reply c ⟨.HexDigits,ρ,src⟩ :=
  ⟨a.part,a.rest,a.split,_,hex_base c,by simp,
    .call (part := a.part) (ts := a.rest) a.member a.enabled a.sub a.checked .done,rfl⟩

private def moreHex (ρ : Env) (a : Reply c ⟨.HexDigits,bindArgs c ρ [.pass .Sep],src⟩)
    (b : Reply c ⟨.HexDigit,zero,a.rest⟩) :
    Reply c ⟨.HexDigits,ρ,src⟩ :=
  let cut : src = (a.part ++ b.part) ++ b.rest :=
    a.split.trans (by rw [List.append_assoc,←b.split])
  let read : D c ρ [.call .HexDigits [.pass .Sep],.call .HexDigit []] src b.rest :=
    a.prepend (b.prepend .done)
  ⟨a.part ++ b.part,b.rest,cut,_,hex_step c,by simp,
    Eq.mp (congrArg (fun ts => D c ρ [.call .HexDigits [.pass .Sep],.call .HexDigit []]
      ts b.rest) cut) read,rfl⟩

/-- A braced code point must consume the whole run of hexadecimal digits
before the closing brace. Build its left spine at that width. Each leaf
still derives HexDigit in the generated grammar and the parent CodePoint
still checks the exact mathematical bound. -/
private def digits (find : Find c) (ts : Stream) :
    Nat → (ρ : Env) → Option (Reply c ⟨.HexDigits,ρ,ts⟩)
  | 0, _ => none
  | 1, ρ => (find ⟨.HexDigit,zero,ts⟩).map (firstHex ρ)
  | n+2, ρ => do
    let a ← digits find ts (n+1) (bindArgs c ρ [.pass .Sep])
    let b ← find ⟨.HexDigit,zero,a.rest⟩
    return moreHex ρ a b

/-- The call graph after factoring out left recursion. Unlike a bound
on search fuel, this does not constrain the number of hexadecimal digits. -/
private def rank : NT → Nat
  | .DoubleStringCharacter | .SingleStringCharacter => 5
  | .EscapeSequence => 4
  | .UnicodeEscapeSequence | .LegacyOctalEscapeSequence => 3
  | .CodePoint | .Hex4Digits | .CharacterEscapeSequence => 2
  | .HexDigits | .HexEscapeSequence | .NonZeroOctalDigit
  | .LineContinuation | .NonEscapeCharacter => 1
  | _ => 0

private def levels : List NT :=
  [.DoubleStringCharacter,.SingleStringCharacter,.EscapeSequence,.UnicodeEscapeSequence,
   .LegacyOctalEscapeSequence,.CodePoint,.Hex4Digits,.CharacterEscapeSequence,.HexDigits,
   .HexEscapeSequence,.NonZeroOctalDigit,.LineContinuation,.NonEscapeCharacter,
   .LineTerminatorSequence,.SourceCharacter,.NonOctalDecimalEscapeSequence,
   .ZeroToThree,.FourToSeven,.OctalDigit,.SingleEscapeCharacter,.HexDigit]

private def covered (nt : NT) : Atom → Bool
  | .call child _ =>
    levels.contains child && (rank child < rank nt || (child == .HexDigits && nt == .HexDigits))
  | .char _ | .chars _ | .look .. => true
  | _ => false

/-- Check the bound against every generated rule of each reachable
nonterminal. HexDigits is interpreted directly with Sep disabled. -/
private theorem closed (c : Config) :
    levels.all (fun nt => (productions c nt).all fun r =>
      (nt == .HexDigits && r.conditions.contains (.Sep,true)) || r.rhs.all (covered nt)) = true :=
  by rfl

private def findAt (c : Config) : Nat → Find c
  | 0 => rows (fun _ => none)
  | n+1 => fun
    | ⟨.HexDigits,ρ,ts⟩ =>
      let width := (ts.takeWhile fun t => HexDigit.contains (t.text.map Fin.val)).length
      digits (findAt c n) ts width ρ
    | q => rows (findAt c n) q

private def character (c : Config) (q : Query) := findAt c (rank q.nt) q

variable {b : Bool} {ρ : Env} {body : List Atom} {rest : Stream}

/-- A suffix ends immediately before the final quote. Its shared span is
retained so that extending it need not traverse the following characters. -/
private inductive Suffix (c : Config) (b : Bool) : Stream → Type where
  | empty : Suffix c b (input [quote b])
  | nonempty {src : Stream} (part : Stream) (eq : src = part ++ input [quote b])
      (read : D c zero [.call (charNT b) [],more b] src (input [quote b])) :
      Suffix c b src

private def Suffix.part : Suffix c b src → Stream
  | .empty => []
  | .nonempty chars _ _ => chars

private theorem Suffix.split (s : Suffix c b src) :
    src = s.part ++ input [quote b] := by
  cases s with
  | empty => rfl
  | nonempty _ eq _ => exact eq

private def Suffix.place (s : Suffix c b src)
    (next : D c ρ body (input [quote b]) rest) :
    D c ρ (more b :: body) src rest :=
  match s with
  | .empty => .skip next
  | .nonempty part eq read =>
    .take (Eq.mp (congrArg (fun ts => D c ρ (.call (charsNT b) [] :: body) ts rest) eq.symm)
      (.call (part := part) (body_rule c b) (by simp) (eq ▸ read) rfl next))

private def Suffix.plain (s : Suffix c b src) (p : CodePoint)
    (check : (outside b).holds c [p.val]) : Suffix c b (cp p :: src) :=
  .nonempty (⟨[p],false,[]⟩ :: s.part) (congrArg (List.cons _) s.split)
    (.call (part := input [p]) (ts := src) (char_rule c b) (by simp)
      (.call (part := input [p]) (ts := src) (source_rule c) (by simp)
        (.char (p := p) rfl .done) rfl .done) check (s.place .done))

private def Suffix.extend (a : Reply c ⟨charNT b,zero,src⟩) (s : Suffix c b a.rest) :
    Suffix c b src :=
  .nonempty (a.part ++ s.part) (a.split.trans (by rw [List.append_assoc,←s.split]))
    (a.prepend (s.place .done))

/-- Keep one marker per initial code point. Every extension, including an
escape, consumes at least one point and retains the entire following input. -/
private def scan (c : Config) (b : Bool) : Stream → (src : Stream) → Option (Suffix c b src)
  | [], _ => none
  | _ :: _, [] => none
  | _ :: _, [⟨[p],false,[]⟩] => if h : p = quote b then some (h.symm ▸ .empty) else none
  | _ :: steps, ⟨[p],false,[]⟩ :: xs =>
    if h : (outside b).holds c [p.val] then
      (scan c b steps xs).map fun s => s.plain p h
    else do
      let a ← character c ⟨charNT b,zero,cp p :: xs⟩
      if a.part ≠ [] then
        let s ← scan c b steps a.rest
        return Suffix.extend a s
      else none
  | _, _ => none

private def Suffix.literal (s : Suffix c b src) (ρ : Env) :
    D c ρ [.call .StringLiteral []] (cp (quote b) :: src) [] :=
  let part := (cp (quote b) :: src)
  let read : D c (bindArgs c ρ [])
      [.chars [(quote b).val],more b,.chars [(quote b).val]] part [] :=
    .chars (ps := [quote b]) (ts := src) rfl
      (s.place (.chars (ps := [quote b]) (ts := []) rfl .done))
  Eq.mp (congrArg (fun ts => D c ρ [.call .StringLiteral []] ts []) (List.append_nil part))
    (.call (part := part) (ts := []) (literal_rule c b) (by simp)
      ((List.append_nil part).symm ▸ read) rfl .done)

/-- Only plain StringLiteral references occur in the generated token rules.
All other token goals and all unsupported forms retain the usual query. -/
def derive (c : Config) (ρ : Env) : (args : List Argument) →
    (nt : NT) → (src : Source) → Option (D c ρ [.call nt args] (input src) [])
  | [], .StringLiteral, p :: xs =>
    if h : p = quote true then
      (scan c true (input xs) (input xs)).map fun s => h.symm ▸ s.literal ρ
    else if h : p = quote false then
      (scan c false (input xs) (input xs)).map fun s => h.symm ▸ s.literal ρ
    else none
  | _, _, _ => none

theorem only {args : List Argument} {nt : NT} {src : Source}
    {d : D c ρ [.call nt args] (input src) []}
    (hit : derive c ρ args nt src = some d) : args = [] ∧ nt = .StringLiteral := by
  unfold derive at hit
  split at hit
  · exact ⟨rfl,rfl⟩
  · contradiction

end Ecma262.Grammar.Chart.StringToken
