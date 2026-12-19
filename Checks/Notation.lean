import Ecma262.Grammar.Notation

namespace Checks.Notation
open Ecma262 Ecma262.Grammar Ecma262.Grammar.Notation

private def off : Env := fun _ => false
private def tok (src : Source) (leading : Source := []) : Token := ⟨src,containsLT leading,leading⟩
private def newToken := tok [110,101,119]
private def dot := tok [46] [32]
private def target := tok [116,97,114,103,101,116]

/-- The syntactic grammar sees three tokens, with a space before the dot. -/
theorem new_target : Nonempty (Parse {} .NewTarget [] [newToken,dot,target]) := by
  refine ⟨.call (part := [newToken,dot,target]) (r := ⟨[],_,.always⟩)
    (.head _) (by simp) ?_ rfl .done⟩
  exact .word rfl (.word rfl (.word rfl .done))

private theorem new_target_size (ts : Stream) (d : Parse {} .NewTarget [] ts) :
    ts.length = 3 := by
  cases d with
  | call rule _ children _ done =>
    cases done
    change _ ∈ rulesNewTarget at rule
    rw [rulesNewTarget,List.mem_singleton] at rule
    subst_vars
    simp only [List.append_nil] at children ⊢
    cases children with
    | word _ next => cases next with
      | word _ next => cases next with
        | word _ done => cases done; rfl

theorem tar_get :
    ¬ Nonempty (Parse {} .NewTarget []
      [newToken,dot,tok [116,97,114],tok [103,101,116] [32]]) := by
  rintro ⟨p⟩
  have h := new_target_size _ p
  contradiction

theorem escaped_target : ¬Derives {} off [.word (ascii "target")]
    [tok [116,97,114,103,101,92,117,48,48,55,52]] [] := by
  rw [whole_token]
  decide

private def hexHead : List Atom := [.chars [48,120],.call .HexDigits [.pass .Sep]]

theorem hex_shorthand :
    ⟨[],hexHead,.always⟩ ∈ productions c .HexIntegerLiteral ∧
    (Derives c ρ hexHead ts rest ↔
      Derives c ρ [.chars [48],.chars [120],.call .HexDigits [.pass .Sep]] ts rest) := by
  refine ⟨.head _,?_⟩
  rw [show hexHead = [.chars [48,120]] ++ [.call .HexDigits [.pass .Sep]] from rfl,
    Chart.Body.append_iff,show [Atom.chars [48],.chars [120],.call .HexDigits [.pass .Sep]] =
      [.chars [48],.chars [120]] ++ [.call .HexDigits [.pass .Sep]] from rfl,
    Chart.Body.append_iff]
  exact exists_congr fun _ => and_congr_left fun _ => standalone [48,120]

theorem decode_hex :
    decode [.terminal (input [48,120])] =
      [.terminal (input [48]),.terminal (input [120])] := by rfl

theorem combinations_return_in :
    combinations [.Return,.In] = [[],[.In],[.Return],[.Return,.In]] := by rfl

theorem explicit_effects :
    suffix (fun p => p == .Yield) [.pass .Yield,.pass .Await,.on .In,.off .Return] =
      [.Yield,.In] := by rfl

theorem variable_declaration (c : Config) :
    alternatives c .VariableDeclaration [.In] =
      [([.call .BindingIdentifier []],.always),
       ([.call .BindingIdentifier [],.call .Initializer [.on .In]],.always),
       ([.call .BindingPattern [],.call .Initializer [.on .In]],.always)] := by rfl

theorem for_statement (c : Config) :
    ((productions c .ForStatement).map (fun r => (expand off r.rhs).length)) = [8,4,4] := by rfl

theorem binary_digit (src : Source) :
    lexical c .BinaryDigit src [] ↔ src.map Fin.val = [48] ∨ src.map Fin.val = [49] := by
  have eq : productions c .BinaryDigit = rows .chars [[48],[49]] := rfl
  rw [←denotes_rows eq src]
  simp

theorem separator_empty (ts : Stream) :
    Derives c ρ [.call .TimeSeparator [.off .Extended]] ts ts :=
  empty_derivation _ _ _ _ _ (.inr ⟨rfl,rfl⟩)

theorem separator_required (ts : Stream) :
    ¬Derives c ρ [.call .TimeSeparator [.on .Extended]] ts ts := by
  rw [show Derives c ρ [.call .TimeSeparator [.on .Extended]] ts ts ↔ _ from
    row_iff (part := [])]
  rintro ⟨r,mem,ok,sub,_⟩
  change r ∈ rulesTimeSeparator at mem
  simp only [rulesTimeSeparator,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · obtain ⟨ps,eq,txt⟩ := chars_iff.mp sub
    have eq' : input ps = [] := (List.append_cancel_right eq).symm
    have nil : ps = [] := input_inj eq'
    subst ps
    contradiction
  · contradiction

theorem optional_eof : lexical {} .OptionalChainingPunctuator [63,46] [] :=
  (optional_chaining {} []).mpr fun h =>
    Bool.noConfusion (((named_lookaheads {} []).1).mpr h)

theorem optional_before_digit :
    ¬lexical {} .OptionalChainingPunctuator [63,46,50] [50] :=
  fun d => (optional_chaining {} [50]).mp d ((named_lookaheads {} [50]).1.mp rfl)

private def asyncFunction : List Look :=
  [.word [ascii "async"],.noLT,.word [ascii "function"]]

private def async := tok [97,115,121,110,99]
private def fn (leading : Source) := tok [102,117,110,99,116,105,111,110] leading

theorem line_inside_lookahead :
    Prefix asyncFunction [async,fn [32]] ∧
    ¬ Prefix asyncFunction [async,fn [47,42,10,42,47]] := by
  rw [←prefix_iff,←prefix_iff]
  exact ⟨rfl,fun h => Bool.noConfusion h⟩

theorem async_eof (b : Bool) :
    Derives c ρ [.look b [asyncFunction]] [async] [async] ↔ b = false := by
  rw [short_lookahead,empty_iff,and_iff_left rfl]
  intro seq h
  rw [List.mem_singleton.mp h]
  decide

theorem double_look :
    namedPrefix c .ClassSetReservedDoublePunctuator [38,38,99] ∧
    ¬namedPrefix c .ClassSetReservedDoublePunctuator [38] := by
  rw [←(named_lookaheads c [38,38,99]).2.2.2,←(named_lookaheads c [38]).2.2.2]
  exact ⟨rfl,fun h => Bool.noConfusion h⟩

theorem reserved_exclusion (rest : Stream) :
    ¬Derives c ρ [.call .Identifier []] (newToken :: rest) rest := by
  intro parse
  exact ((identifier_iff _).mp parse).2 (((named_exclusions c).1 _).mp (by decide))

theorem whole_spelling :
    ¬lexical c .ReservedWord [110,101,119,120] [] := by
  rw [←(named_exclusions c).1]
  decide

theorem surrogate_source :
    lexical c .SourceCharacter [0xd800] [] ∧
    lexical c .UnicodeLeadSurrogate [0xd800] [] ∧
    ¬lexical c .UnicodeTrailSurrogate [0xd800] [] := by
  refine ⟨(descriptive_phrase (left := [0xd800]) .source).mpr ⟨_,rfl,trivial⟩,
    (descriptive_phrase (left := [0xd800]) .lead).mpr ⟨_,rfl,by simp [Phrase.describes]; decide⟩,?_⟩
  intro h
  obtain ⟨p,eq,ok⟩ := (descriptive_phrase (left := [0xd800]) .trail).mp h
  cases eq
  exact (by simp [Phrase.describes]; decide : ¬Phrase.describes 0xd800 .trail) ok

end Checks.Notation
