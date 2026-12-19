module

public import Ecma262.Grammar.DynamicEarlyAudit
public import Ecma262.Grammar.TokenAudit.FastIdentifier.Ascii
public import Ecma262.Grammar.TokenAudit.FastPunctuation.Search
public import Ecma262.Grammar.TriviaAudit

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.DynamicEarlyAudit.Head
open Grammar SourceCode TokenAudit ASI

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {c : Config} {source pending chunk next : Source} {t : Token}

/-- Every possible pair of lexical goal bits must read this token,
including its pending trivia. The bit corresponding to the token is
a copy, not an insertion. -/
def Reads (c : Config) (pending source : Source) (t : Token) (next : Source) : Prop :=
  ∀ ⦃goal args prev gs actual marks⦄,
    Lexed c goal args prev false pending gs source actual (false :: marks) →
      ∃ rem tail, actual = t :: tail ∧
        Lexed c goal args (prev ++ [t]) false [] rem next tail marks

private theorem read (long : ∀ g, Longest c g source chunk next)
    (save : ¬trivia c source next) (pending : Source) :
    Reads c pending source ⟨chunk,containsLT pending,pending⟩ next := by
  intro goal args prev gs actual marks lex
  generalize eq : false :: marks = bits at lex
  cases lex with
  | eof =>
    have parts := (long .div).parts
    exact False.elim ((long .div).nonempty (List.append_eq_nil_iff.mp parts.symm).1)
  | discard _ step skip _ =>
    obtain ⟨rfl,rfl⟩ := (long _).unique step
    exact False.elim (save skip)
  | @emit insert _ _ _ _ _ _ _ _ _ _ _ _ _ step _ later =>
    obtain ⟨rfl,rfl⟩ := (long _).unique step
    cases insert with
    | true => simp [emitMask] at eq
    | false =>
      obtain rfl := (List.cons.inj eq).2
      exact ⟨_,_,rfl,later⟩

theorem Reads.space (word : Reads c [32] source t next) :
    Reads c [] (32 :: source) t next := by
  intro goal args prev gs actual marks lex
  cases gs with
  | nil => cases lex
  | cons rt gs =>
    cases rt
    exact word ((TriviaAudit.whitespace (by rw [FormatControls.white_iff]; decide) (by simp)).mp lex).2

private theorem name {p endChar : CodePoint} (a : RawName.allowed true p)
    (chars : chunk.all (RawName.allowed false)) (clean : endChar ≠ 92)
    (boundary : RawName.allowed false endChar = false) (pending tail : Source) :
    Reads c pending (p :: (chunk ++ endChar :: tail)) ⟨p::chunk,containsLT pending,pending⟩
      (endChar :: tail) := by
  rw [RawName.allowed_eq] at a boundary
  have ok : RawName.Clean chunk :=
    fun q mem => (RawName.allowed_eq false q).symm.trans (List.all_eq_true.mp chars q mem)
  exact read (fun _ => RawName.longest (rest := endChar :: tail) (chunk := chunk) a ok ⟨clean,boundary⟩) (RawName.keep a) _

def fn : Source := [102,117,110,99,116,105,111,110]
def async : Source := [97,115,121,110,99]
def anon : Source := [97,110,111,110,121,109,111,117,115]

theorem read_fn (tail : Source) {p : CodePoint} (sep : p = 32 ∨ p = 42) (pending : Source) :
    Reads c pending (fn ++ p :: tail) ⟨fn,containsLT pending,pending⟩ (p :: tail) := by
  rcases sep with rfl|rfl <;>
    exact name (p := 102) (chunk := [117,110,99,116,105,111,110]) (by decide) (by decide)
      (by decide) (by decide) pending tail

theorem read_async (tail : Source) :
    Reads c [] (async ++ 32 :: tail) ⟨async,false,[]⟩ (32 :: tail) :=
  name (p := 97) (chunk := [115,121,110,99]) (endChar := 32) (by decide) (by decide)
    (by decide) (by decide) [] tail

theorem read_anon (tail : Source) :
    Reads c [] (32 :: (anon ++ 40 :: tail)) ⟨anon,false,[32]⟩ (40 :: tail) :=
  Reads.space (name (p := 97) (chunk := [110,111,110,121,109,111,117,115]) (endChar := 40)
    (by decide) (by decide) (by decide) (by decide) [32] tail)

open FastPunctuation in
private theorem punct {p : CodePoint} {tail : Source}
    (first : p.val ∈ heads) (guard : ∀ g, clean g p tail)
    (plain : p ≠ 63) (one : best (p :: tail) (bucket p) = 1) :
    Reads c [] (p :: tail) ⟨[p],false,[]⟩ tail := by
  apply read _ (keep (safe first (guard .div)))
  intro g
  have h := longest (safe first (guard g)) (fun e => plain e.1)
    (by rw [one]; decide) (c := c)
  rw [one] at h
  exact h

theorem read_star (tail : Source) : Reads c [] (42 :: 32 :: tail) ⟨[42],false,[]⟩ (32 :: tail) :=
  punct (by decide) (fun _ => rfl) (by decide) rfl

theorem read_open (tail : Source) : Reads c [] (40 :: tail) ⟨[40],false,[]⟩ tail :=
  punct (by decide) (fun _ => rfl) (by decide) rfl

end Ecma262.Runtime.DynamicEarlyAudit.Head
