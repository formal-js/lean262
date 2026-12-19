module

public import Ecma262.Grammar.Notation.OneOf

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Grammar.Notation

variable {c : Config} {ρ : Env} {ts rest : Stream} {xs : List Look}
  {alts : List (List Look)} {src left tail : Source} {nt : NT}

/-- The lookahead words match the whole proposed prefix. A line
restriction constrains the next token, including its preceding trivia. -/
inductive Matches : List Look → Stream → Stream → Prop
  | nil : Matches [] [] after
  | word (mem : t.text.map Fin.val ∈ opts) (next : Matches more part after) :
      Matches (.word opts :: more) (t :: part) after
  | line (line : ∀ t ts, part ++ after = t :: ts → t.lineBefore = false)
      (next : Matches more part after) : Matches (.noLT :: more) part after

def Prefix (seq : List Look) (tokens : Stream) :=
  ∃ part after, tokens = part ++ after ∧ Matches seq part after

private theorem sameLine_iff :
    sameLine ts = true ↔ ∀ t more, ts = t :: more → t.lineBefore = false := by
  cases ts <;> simp [sameLine]

theorem prefix_iff : ahead xs ts = true ↔ Prefix xs ts := by
  induction xs generalizing ts with
  | nil =>
    exact iff_of_true rfl ⟨[],ts,rfl,.nil⟩
  | cons a xs ih =>
    cases a with
    | noLT =>
      rw [ahead,Bool.and_eq_true,sameLine_iff,ih]
      constructor
      · rintro ⟨h,part,after,rfl,m⟩
        exact ⟨part,after,rfl,.line h m⟩
      · rintro ⟨part,after,rfl,m⟩
        cases m with | line h next => exact ⟨h,_,_,rfl,next⟩
    | word opts =>
      constructor
      · cases ts with
        | nil => intro h; contradiction
        | cons t ts =>
          rw [ahead,Bool.and_eq_true,List.contains_iff_mem,ih]
          rintro ⟨mem,part,after,rfl,m⟩
          exact ⟨t :: part,after,rfl,.word mem m⟩
      · rintro ⟨part,after,rfl,m⟩
        cases m with
        | word mem next =>
          rw [List.cons_append,ahead,Bool.and_eq_true,List.contains_iff_mem,ih]
          exact ⟨mem,_,_,rfl,next⟩

/-- Positive lookahead requires a matching prefix, negative lookahead
excludes all of them. Both leave the input unchanged. -/
theorem lookahead_iff (b : Bool) (body : List Atom) :
    Derives c ρ (.look b alts :: body) ts rest ↔
      (if b then ∃ seq ∈ alts, Prefix seq ts else ∀ seq ∈ alts, ¬Prefix seq ts) ∧
      Derives c ρ body ts rest := by
  have test : alts.any (fun a => ahead a ts) = b ↔
      (if b then ∃ seq ∈ alts, Prefix seq ts else ∀ seq ∈ alts, ¬Prefix seq ts) := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.any_eq_true,
      ←Bool.not_eq_true,prefix_iff,not_exists,not_and]
  rw [←test]
  constructor
  · rintro ⟨d⟩
    cases d with | look guard next => exact ⟨guard,⟨next⟩⟩
  · rintro ⟨guard,⟨next⟩⟩; exact ⟨.look guard next⟩

def width : List Look → Nat
  | [] => 0
  | .noLT :: more => width more
  | .word _ :: more => width more + 1

theorem prefix_bound (h : Prefix xs ts) : width xs ≤ ts.length := by
  obtain ⟨part,after,rfl,m⟩ := h
  have len : width xs = part.length := by induction m <;> simp [width, *]
  simp [len]

theorem short_lookahead (short : ∀ seq ∈ alts, ts.length < width seq) (b : Bool) (body : List Atom) :
    Derives c ρ (.look b alts :: body) ts rest ↔
      b = false ∧ Derives c ρ body ts rest := by
  have no (seq) (mem : seq ∈ alts) : ¬Prefix seq ts :=
    fun h => Nat.not_lt_of_le (prefix_bound h) (short _ mem)
  rw [lookahead_iff]
  cases b <;> simp <;> grind

theorem empty_prefix (h : [] ∈ alts) (b : Bool) (body : List Atom) :
    Derives c ρ (.look b alts :: body) ts rest ↔
      b = true ∧ Derives c ρ body ts rest := by
  rw [lookahead_iff]
  have yes : ∃ seq ∈ alts, Prefix seq ts := ⟨[],h,[],ts,rfl,.nil⟩
  have no : ¬∀ seq ∈ alts, ¬Prefix seq ts := by simpa using yes
  cases b <;> simp [yes,no]


def pointSeq (text : List Nat) : List Look := text.map fun n => .word [[n]]

theorem points_prefix (text : List Nat) :
    ahead (pointSeq text) (input src) = true ↔
      ∃ left tail : Source, src = left ++ tail ∧ left.map Fin.val = text := by
  induction text generalizing src with
  | nil => simp [pointSeq,ahead]
  | cons n ns ih =>
    cases src with
    | nil =>
      simp [pointSeq,input,ahead]
    | cons p ps =>
      change (([[n]].contains [p.val]) && ahead (pointSeq ns) (input ps)) = true ↔ _
      rw [Bool.and_eq_true,List.contains_iff_mem,List.mem_singleton,ih]
      constructor
      · rintro ⟨eq,left,tail,rfl,m⟩
        exact ⟨p :: left,tail,rfl,by simp [m,(List.cons.inj eq).1]⟩
      · rintro ⟨_|⟨q,qs⟩,tail,eq,m⟩
        · contradiction
        · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          obtain ⟨rfl,rfl⟩ := List.cons.inj m
          exact ⟨rfl,qs,tail,rfl,rfl⟩

def namedPrefix (c : Config) (nt : NT) (src : Source) : Prop :=
  ∃ tail, lexical c nt src tail

theorem named_prefix {opts : List (List Nat)} (rowsEq : productions c nt = rows .chars opts) :
    (opts.map pointSeq).any (fun seq => ahead seq (input src)) = true ↔ namedPrefix c nt src := by
  simp only [List.any_eq_true,List.mem_map]
  constructor
  · rintro ⟨_,⟨text,mem,rfl⟩,test⟩
    obtain ⟨left,tail,rfl,rfl⟩ := (points_prefix text).mp test
    exact ⟨tail,(finite_text rowsEq).mpr mem⟩
  · rintro ⟨tail,⟨d⟩⟩
    obtain ⟨text,mem,sub⟩ := (rows_iff rowsEq).mp ⟨d⟩
    obtain ⟨left,rfl,m⟩ := chars_input.mp sub
    exact ⟨_,⟨text,mem,rfl⟩,(points_prefix text).mpr ⟨left,tail,rfl,m⟩⟩

theorem single_point_prefix {opts : List (List Nat)} (rowsEq : productions c nt = rows .chars opts)
    (one : ∀ text ∈ opts, text.length = 1) :
    ahead [.word opts] (input src) = true ↔ namedPrefix c nt src := by
  rw [←named_prefix rowsEq,List.any_eq_true]
  constructor
  · cases src with
    | nil => intro h; contradiction
    | cons p ps =>
      change (opts.contains [p.val] && true) = true → _
      intro yes
      have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).1
      exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,(points_prefix _).mpr ⟨[p],ps,rfl,rfl⟩⟩
  · rintro ⟨seq,mem,h⟩
    obtain ⟨text,inc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨left,tail,rfl,m⟩ := (points_prefix text).mp h
    have len := one _ inc
    rw [←m,List.length_map] at len
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp len
    rw [←m] at inc
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr inc,rfl⟩

/-- The four nonterminal-valued lookahead sets in the pinned grammar.
The double punctuators each contribute two code points to the test. -/
theorem named_lookaheads (c : Config) (src : Source) :
    (ahead [.word DecimalDigit] (input src) = true ↔ namedPrefix c .DecimalDigit src) ∧
    (ahead [.word OctalDigit] (input src) = true ↔ namedPrefix c .OctalDigit src) ∧
    (ahead [.word HexDigit] (input src) = true ↔ namedPrefix c .HexDigit src) ∧
    ((ClassSetReservedDoublePunctuator.map pointSeq).any (fun seq => ahead seq (input src)) =
       true ↔ namedPrefix c .ClassSetReservedDoublePunctuator src) := by
  exact ⟨single_point_prefix rfl (by decide),single_point_prefix rfl (by decide),
         single_point_prefix rfl (by decide),named_prefix rfl⟩

theorem double_punctuator_rule (c : Config) :
    ⟨[],[.look false (ClassSetReservedDoublePunctuator.map pointSeq),.call .SourceCharacter []],
      .exclude ClassSetSyntaxCharacter⟩ ∈ productions c .ClassSetCharacter := .head _

theorem optional_chaining (c : Config) (tail : Source) :
    lexical c .OptionalChainingPunctuator ([63,46] ++ tail) tail ↔
      ¬namedPrefix c .DecimalDigit tail := by
  have row : productions c .OptionalChainingPunctuator =
      [⟨[],[.chars [63,46],.look false [[.word DecimalDigit]]],.always⟩] := rfl
  unfold lexical
  rw [show input ([63,46] ++ tail) = input [63,46] ++ input tail from List.map_append,
      single_row row,and_iff_left (by rfl),Chart.Body.cons_iff]
  rw [←(named_lookaheads c tail).1]
  constructor
  · rintro ⟨mid,_,sub⟩
    obtain ⟨guard,done⟩ := (lookahead_iff _ _).mp sub
    cases empty_iff.mp done
    simp [prefix_iff] at guard ⊢
    exact guard
  · intro no
    refine ⟨input tail,⟨.chars (ps := [63,46]) rfl .done⟩,(lookahead_iff ..).mpr ⟨?_,⟨.done⟩⟩⟩
    simpa [prefix_iff] using no

end Ecma262.Grammar.Notation
