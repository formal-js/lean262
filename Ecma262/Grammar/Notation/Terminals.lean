module

public import Ecma262.Grammar.Notation.Expansion
public import Ecma262.Grammar.Tree

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation

variable {c : Config} {ρ : Env} {ts rest : Stream} {text : List Nat}
  {src left tail : Source} {nt : NT} {k : Class}

theorem input_inj {a b : Source} (h : input a = input b) : a = b := Grammar.input_injective h

theorem spelling_input (ps : Source) : spelling (input ps) = ps.map Fin.val := Grammar.spelling_of_input ps

theorem chars_iff : Derives c ρ [.chars text] ts rest ↔
    ∃ ps : Source, ts = input ps ++ rest ∧ ps.map Fin.val = text := by
  constructor
  · rintro ⟨d⟩
    cases d with | chars eq next => cases next; exact ⟨_,rfl,eq⟩
  · rintro ⟨_,rfl,eq⟩; exact ⟨.chars eq .done⟩

theorem word_iff : Derives c ρ [.word text] ts rest ↔
    ∃ t : Token, ts = t :: rest ∧ t.text.map Fin.val = text := by
  constructor
  · rintro ⟨d⟩
    cases d with | word eq next => cases next; exact ⟨_,rfl,eq⟩
  · rintro ⟨_,rfl,eq⟩; exact ⟨.word eq .done⟩

theorem chars_input : Derives c ρ [.chars text] (input src) (input tail) ↔
    ∃ ps : Source, src = ps ++ tail ∧ ps.map Fin.val = text := by
  rw [chars_iff]
  apply exists_congr
  intro ps
  have eq : input (ps ++ tail) = input ps ++ input tail := List.map_append
  rw [←eq]
  exact and_congr_left fun _ => ⟨input_inj,congrArg input⟩

theorem chars_part : Derives c ρ [.chars text] (input (left ++ tail)) (input tail) ↔
    left.map Fin.val = text := by
  rw [chars_input]
  simp

/-- A fixed-width code-point run is equivalent to adjacent standalone
symbols with no possible intervening trivia, regardless of the suffix. -/
theorem standalone (text : List Nat) :
    Derives c ρ [.chars text] ts rest ↔
      Derives c ρ (text.map fun n => .chars [n]) ts rest := by
  induction text generalizing ts with
  | nil => simp [chars_iff,empty_iff,input]
  | cons p ps ih =>
    rw [List.map_cons,Chart.Body.cons_iff (.chars [p])]
    simp only [←ih,chars_iff]
    constructor
    · rintro ⟨xs,rfl,eq⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨_,⟨[x],rfl,rfl⟩,xs,rfl,rfl⟩
    · rintro ⟨_,⟨xs,rfl,eq⟩,ys,rfl,eq'⟩
      refine ⟨xs ++ ys,by simp [input],?_⟩
      rw [List.map_append,eq,eq']; rfl

/-- A word token is a single terminal even when its text is a run of
several code points. Escaped spellings and visually similar characters
are tested by exact code point equality. -/
theorem whole_token (t : Token) :
    Derives c ρ [.word text] (t :: rest) rest ↔ t.text.map Fin.val = text := by
  simp [word_iff]

/-- Decode the compact forest, splitting each run of code-point terminals
and retaining the lexical subtree attached to a syntactic token. -/
def decodeStep : Node → List (List Node) → List Node
  | .terminal span, _ => span.map fun t => .terminal [t]
  | .token n t _, below => [.token n t below.flatten]
  | .production n span env _, below => [.production n span env below.flatten]

def decode (forest : List Node) : List Node := (Node.foldChildren decodeStep forest).flatten

theorem decode_cons (x : Node) (xs : List Node) :
    decode (x :: xs) = decodeStep x (Node.foldChildren decodeStep x.children) ++ decode xs := by
  cases x <;> rfl

theorem decode_span (xs : List Node) : (decode xs).flatMap Node.span = xs.flatMap Node.span := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [decode_cons,List.flatMap_append,ih]
    cases x <;> simp [decodeStep,Node.span,List.flatMap_map]

theorem terminal_spans (d : Derivation c g ρ body ts rest) :
    (decode d.forest).flatMap Node.span ++ rest = ts := by
  rw [decode_span,d.forest_span]

private def units : Node → List Bool → Bool
  | .terminal span, _ => span.length == 1
  | _, below => below.all id

private theorem units_append (xs ys : List Node) :
    Node.foldChildren units (xs ++ ys) =
      Node.foldChildren units xs ++ Node.foldChildren units ys := by
  induction xs <;> simp_all [Node.foldChildren]

private theorem leaves (span : Stream) :
    (Node.foldChildren units (span.map fun t => Node.terminal [t])).all id = true := by
  induction span <;> simp_all [Node.foldChildren,Node.fold,units]

/-- Every terminal in the decoded parse tree, including terminals
inside lexical children, occupies exactly one alphabet element. -/
theorem single_terminals (xs : List Node) : (Node.foldChildren units (decode xs)).all id = true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [decode_cons,units_append,List.all_append,single_terminals xs,Bool.and_true]
    cases x with
    | terminal span => exact leaves span
    | token _ _ below | production _ _ _ below =>
      change (id (Node.fold units _) && true) = true
      simp only [id,Bool.and_true,Bool.true_and,Node.fold,units]
      exact single_terminals below
termination_by sizeOf xs
decreasing_by all_goals simp_wf; omega


/-- The consumed part is uniquely determined by the requested endpoint. -/
theorem row_iff {args : List Argument} {part : Stream} :
    Derives c ρ [.call nt args] (part ++ rest) rest ↔
      ∃ r ∈ productions c nt, enabled (suffix ρ args) r = true ∧
        Derives c (bindArgs c ρ args) r.rhs (part ++ rest) rest ∧
        r.check.holds c (spelling part) = true := by
  rw [alternative_iff]
  constructor
  · rintro ⟨r,_,mem,eq,ok,sub,chk⟩
    cases List.append_cancel_right eq
    exact ⟨r,mem,ok,sub,chk⟩
  · rintro ⟨r,mem,ok,sub,chk⟩
    exact ⟨r,part,mem,rfl,ok,sub,chk⟩

theorem single_row {part : Stream} {body : List Atom} {chk : Condition}
    (h : productions c nt = [⟨[],body,chk⟩]) :
    Derives c ρ [.call nt []] (part ++ rest) rest ↔
      Derives c (fun _ => false) body (part ++ rest) rest ∧
      chk.holds c (spelling part) = true := by
  rw [row_iff,h]
  simp only [List.mem_singleton,exists_eq_left]
  exact and_iff_right rfl

inductive Phrase where
  | source | start | continuation | lead | trail
  deriving DecidableEq

def Phrase.name : Phrase → NT
  | .source => .SourceCharacter
  | .start => .UnicodeIDStart
  | .continuation => .UnicodeIDContinue
  | .lead => .UnicodeLeadSurrogate
  | .trail => .UnicodeTrailSurrogate

def Phrase.kind : Phrase → Class
  | .source => .any
  | .start => .idStart
  | .continuation => .idContinue
  | .lead => .lead
  | .trail => .trail

def Phrase.describes (p : CodePoint) : Phrase → Prop
  | .source => True
  | .start => ID_Start p.val = true
  | .continuation => ID_Continue p.val = true
  | .lead => 0xd800 ≤ p.val ∧ p.val ≤ 0xdbff
  | .trail => 0xdc00 ≤ p.val ∧ p.val ≤ 0xdfff

theorem descriptive_phrase (f : Phrase) :
    Derives c ρ [.call f.name []] (input (left ++ tail)) (input tail) ↔
      ∃ p : CodePoint, left = [p] ∧ f.describes p := by
  have row : productions c f.name = [⟨[],[.char f.kind],.always⟩] := by cases f <;> rfl
  have eq : input (left ++ tail) = input left ++ input tail := List.map_append
  have kind (p : CodePoint) : f.kind.accepts p = true ↔ f.describes p := by
    cases f <;> simp [Phrase.kind,Class.accepts,Phrase.describes] <;> omega
  rw [eq,single_row row,and_iff_left (by rfl)]
  constructor
  · rintro ⟨d⟩
    generalize h : input left ++ input tail = ts at d
    cases d with
    | @char _ _ _ _ _ p yes next =>
      cases next
      have e : input left = input [p] := List.append_cancel_right h
      exact ⟨p,input_inj e,(kind p).mp yes⟩
  · rintro ⟨p,rfl,yes⟩
    exact ⟨.char ((kind p).mpr yes) .done⟩

end Ecma262.Grammar.Notation
