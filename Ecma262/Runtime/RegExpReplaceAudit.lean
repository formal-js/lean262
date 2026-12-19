module

public import Ecma262.Runtime.RegExpReplaceAudit.Output
public import Ecma262.Runtime.RegExp

@[expose] public section

namespace Ecma262.Runtime.RegExpReplaceAudit
open ReferenceRecords OperatorsAudit
open RegExpSymbolFn (Replacement Output prepareReplacement flags fullUnicode)
open SubstitutionAudit (str rendered_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r : Realm} {obj : ObjectId} {s : JSString}
    {h mid f : Heap} {repl : Replacement} {prior : Output} {err : Abrupt}
    {recv arg replacement : Value} {results : List ObjectId}

/-- A write of 2^53 is possible after a custom lastIndex getter and an
empty match. Although outside the safe integer interval, it is represented
exactly. The larger 2^53 + 1 can never be requested. -/
theorem advanced_index {i : Nat} {unicode : Bool}
    (read : readLength δ r obj (key "lastIndex") h f (.ok i)) :
    let n := RegExp.advanceStringIndex s i unicode
    i < n ∧ n ≤ 2^53 ∧ Index.At (Number.ofInt n) n := by
  intro n
  have bound := advance_bound (s := s) (unicode := unicode) (length_bound read)
  obtain ⟨m,exact⟩ := Index.representable n bound.2
  exact ⟨bound.1,bound.2,m,Index.exact_integer exact,exact⟩

theorem unicode_flags (flags : JSString) :
    fullUnicode flags = true ↔ 117 ∈ flags.val ∨ 118 ∈ flags.val := by
  simp [fullUnicode]

theorem global_flags (flags : JSString) : flags.val.contains 103 = true ↔ 103 ∈ flags.val :=
  List.contains_iff_mem

/-- A continued intrinsic search is exactly a failed in-range attempt
without the sticky flag. It has no side effects. In particular arbitrary
choices of starting positions between attempts are excluded. -/
theorem search_more {slots : RegExp.Slots} {i j : Nat} :
    search δ r obj s slots i h f (.ok (.inl j)) ↔
      i ≤ s.val.length ∧ RegExp.matchAt slots s i = some none ∧
      slots.flags.val.contains 121 = false ∧ f = h ∧
      j = RegExp.advanceStringIndex s i (RegExp.hasEitherUnicodeFlag (RegExp.modeOf slots.flags)) := by
  rw [search]
  split
  · rename_i past
    simp [followed_ok,success,Nat.not_le_of_gt past]
  · rename_i valid
    rw [followed_ok]
    constructor
    · rintro ⟨_,_|result,⟨_,found,rfl,eq⟩,stop⟩
      · cases eq
        dsimp only at stop
        split at stop
        · obtain ⟨_,_,_,_,impossible⟩ := followed_ok.mp stop
          cases impossible
        · obtain ⟨rfl,here⟩ := stop
          cases here
          exact ⟨Nat.le_of_not_gt valid,found,Bool.eq_false_iff.mpr (by assumption),rfl,rfl⟩
      · obtain ⟨_,_,_,more⟩ := followed_ok.mp stop
        obtain ⟨_,_,_,_,impossible⟩ := followed_ok.mp more
        cases impossible
    · rintro ⟨_,failed,sticky,rfl,rfl⟩
      refine ⟨f,none,⟨none,failed,rfl,rfl⟩,?_⟩
      simp only [sticky,Bool.false_eq_true,ite_false]
      exact ⟨rfl,rfl⟩

theorem search_progress {slots : RegExp.Slots} {i j : Nat}
    (more : search δ r obj s slots i h f (.ok (.inl j))) :
    i < j ∧ j ≤ 2^53 ∧ f = h := by
  obtain ⟨bound,_,_,rfl,rfl⟩ := search_more.mp more
  have range := advance_bound (s := s)
    (unicode := RegExp.hasEitherUnicodeFlag (RegExp.modeOf slots.flags))
    (Nat.lt_of_le_of_lt bound s.property)
  exact ⟨range.1,range.2,rfl⟩

/-- The completed prefix stores the evolving heap and output cursor.
Each entry performs new property accesses, including repeated identities. -/
inductive Processed (δ : Dispatch) (r : Realm) (s : JSString) (repl : Replacement) :
    List ObjectId → Output → Heap → Heap → Output → Prop
  | nil : Processed δ r s repl [] start fromHeap fromHeap start
  | next (first : edit δ r s repl start result fromHeap after (.ok next))
      (later : Processed δ r s repl rest next after final last) :
      Processed δ r s repl (result :: rest) start fromHeap final last

theorem output_ok {v : Value} :
    output δ r s repl results prior h f (.ok v) ↔
      ∃ last text, Processed δ r s repl results prior h f last ∧
        text.val = last.accumulated.val ++ s.val.drop last.next ∧ v = .string text := by
  induction results generalizing prior h with
  | nil =>
    rw [output,rendered_iff]
    constructor
    · rintro ⟨rfl,t,eq,ok⟩
      exact ⟨_,t,.nil,eq,Except.ok.inj ok⟩
    · rintro ⟨_,t,ran,eq,rfl⟩
      cases ran
      exact ⟨rfl,t,eq,rfl⟩
  | cons result rest ih =>
    rw [output,followed_ok]
    constructor
    · rintro ⟨_,_,first,tail⟩
      obtain ⟨_,_,later,ok,eq⟩ := ih.mp tail
      exact ⟨_,_,.next first later,ok,eq⟩
    · rintro ⟨_,_,ran,ok,eq⟩
      cases ran with
      | next first tail => exact ⟨_,_,first,ih.mpr ⟨_,_,tail,ok,eq⟩⟩

/-- An abrupt output phase is exactly a completed prefix followed by one
failing observation or substitution. Neither concatenation nor the skipped
suffix can supply an exception. -/
theorem output_error :
    output δ r s repl results prior h f (.error err) ↔
      ∃ earlier result later mid last,
        results = earlier ++ result :: later ∧
        Processed δ r s repl earlier prior h mid last ∧
        (observe δ r s result mid f (.error err) ∨
          ∃ after data, observe δ r s result mid after (.ok data) ∧
            replacementText δ r s repl data after f (.error err)) := by
  have edit_bad {p : Output} {x : ObjectId} {before : Heap} :
      edit δ r s repl p x before f (.error err) ↔
        observe δ r s x before f (.error err) ∨
          ∃ after data, observe δ r s x before after (.ok data) ∧
            replacementText δ r s repl data after f (.error err) := by
    simp only [edit,followed_error,commit_never_throws,and_false,exists_false,or_false]
  induction results generalizing prior h with
  | nil =>
    rw [output,rendered_iff]
    constructor
    · rintro ⟨_,_,_,eq⟩; contradiction
    · rintro ⟨earlier,_,_,_,_,eq,_⟩
      cases earlier <;> contradiction
  | cons result rest ih =>
    rw [output,followed_error]
    constructor
    · rintro (bad|⟨_,_,first,tail⟩)
      · exact ⟨[],_,_,_,_,rfl,.nil,edit_bad.mp bad⟩
      · obtain ⟨earlier,_,_,_,_,rfl,later,bad⟩ := ih.mp tail
        exact ⟨result :: earlier,_,_,_,_,rfl,.next first later,bad⟩
    · rintro ⟨earlier,_,_,_,_,eq,done,bad⟩
      cases earlier with
      | nil =>
        cases eq
        cases done
        exact .inl (edit_bad.mpr bad)
      | cons x xs =>
        cases eq
        cases done with
        | next first tail => exact .inr ⟨_,_,first,ih.mpr ⟨xs,_,_,_,_,rfl,tail,bad⟩⟩

/-- Steps 5–6. Non-callable replacements are coerced exactly once before
the flags access, including when no match will be found. -/
def prepare (δ : Dispatch) (r : Realm) (v : Value) : Effect Replacement :=
  followed (slot Cell.callable v) fun callable =>
    if callable then success (.callback v)
    else followed (str δ r v) fun text => success (.template text)

theorem run_prepare :
    run δ (prepareReplacement r replacement) = prepare δ r replacement := by
  simp only [prepareReplacement,prepare,RegExpSymbolFn.string,str,Bind.bind,pure,
    run_bind,run_callable,run_if,run_coercion,run_done]

def readFlags (δ : Dispatch) (r : Realm) (obj : ObjectId) : Effect JSString :=
  followed (readKey δ obj (key "flags")) (str δ r)

theorem run_flags : run δ (flags r obj) = readFlags δ r obj := by
  simp only [flags,readFlags,readKey,Runtime.get,RegExpSymbolFn.string,Bind.bind,run_bind,
    run_invoke,run_coercion]
  rfl

/-- Steps 1–17 of RegExp.prototype [ %Symbol.replace% ]. Only the scope
of this particular call is fixed. Getters, setters, calls and conversions
may themselves execute nested invocations in the same heap. -/
def algorithm (δ : Dispatch) (r : Realm) (recv arg replacement : Value) : Effect Value :=
  match recv with
  | .object obj =>
    followed (str δ r arg) fun input =>
    followed (prepare δ r replacement) fun repl =>
    followed (readFlags δ r obj) fun flags =>
    followed (collection δ r obj input (flags.val.contains 103) (fullUnicode flags))
      fun results => output δ r input repl results {}
  | _ => ReferenceRecords.failure .typeError

theorem run_replace :
    run δ (regExpReplace r recv arg replacement) = algorithm δ r recv arg replacement := by
  cases recv <;> simp only [regExpReplace,requireObject,algorithm,Bind.bind,run_bind,
    run_raise,followed_failure,run_done,followed_success,run_prepare,run_flags,
    run_collection,RegExpSymbolFn.string,run_coercion,str]
  repeat' (apply congrArg (followed _); funext x)
  rw [←run_output]
  exact (run_bind _ _).symm

theorem method_replace :
    run δ (regExpMethod r .replace recv arg replacement) =
      algorithm δ r recv arg replacement := run_replace

theorem collection_abrupt {a b c : Heap} {flags : JSString}
    (input : str δ r arg h a (.ok s)) (ready : prepare δ r replacement a b (.ok repl))
    (read : readFlags δ r obj b c (.ok flags))
    (bad : collection δ r obj s (flags.val.contains 103) (fullUnicode flags) c f (.error err)) :
    Runs δ h (regExpReplace r (.object obj) arg replacement) f (.error err) := by
  change run δ _ _ _ _
  rw [run_replace,algorithm]
  exact .inl ⟨_,_,input,.inl ⟨_,_,ready,.inl ⟨_,_,read,.inr ⟨_,bad,rfl⟩⟩⟩⟩

end Ecma262.Runtime.RegExpReplaceAudit
