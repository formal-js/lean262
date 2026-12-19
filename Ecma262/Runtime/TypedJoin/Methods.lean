module

public import Ecma262.Runtime.TypedJoin.Measure
public import Ecma262.Runtime.TypedIndex.Validation

@[expose] public section

namespace Ecma262.Runtime.TypedJoin
open StandardObjects ReferenceRecords WeakConstructors TypedConstructors
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {h mid z : Heap} {o fn : ObjectId}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {recv sep : Value} {args : List Value} {k : Key} {label name : JSString}
  {op : TypedMethod} {sem : Effect Value} {c backing : Cell}
  {v : TypedArraySlots} {w : TypedWitness} {b : BufferSlots} {n i : Nat}
local notation "dispatch" => ecmaDispatch base opts host policy
open TypedIndex (validate run_validate)
open TypedPublic (Link publicCall)
open ArrayJoin (delimiter result run_indexed)
open OperatorsAudit (run_coercion)

def join (δ : Dispatch) (r : Realm) (recv sep : Value) :=
  followed (validate δ recv) fun w =>
  followed (delimiter δ r sep) fun text =>
    result δ r w.obj w.length text none

def locale (δ : Dispatch) (r : Realm) (recv : Value) :=
  followed (validate δ recv) fun w =>
    result δ r w.obj w.length r.localizedListSeparator (some (key "toLocaleString"))

theorem run_join : run δ (TypedFn.join r recv sep) = join δ r recv sep := by
  simp only [TypedFn.join,join,result,Bind.bind,pure,run_bind,run_validate]
  apply congrArg (followed _)
  funext witness
  by_cases eq : sep = .undefined <;> simp only [eq,ite_true,ite_false,run_coercion,
    SubstitutionAudit.str,run_done,run_bind,run_indexed,delimiter]

theorem run_locale : run δ (TypedFn.toLocaleString r recv) = locale δ r recv := by
  simp only [TypedFn.toLocaleString,locale,result,Bind.bind,pure,run_bind,run_validate,run_indexed,run_done]

theorem public_join (ins : Abstract r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (lit "join") 1 (.typedMethod .join) fn ∧
      ∀ z out, Runs dispatch h (publicCall r (lit "join") recv args) z out ↔
        ArrayPublic.observe r fn (join dispatch r recv (argument args 0)) h z out :=
  TypedPublic.all_methods ins (by decide) run_join

theorem public_locale (ins : Abstract r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h (lit "toLocaleString") 0 (.typedMethod .toLocaleString) fn ∧
      ∀ z out, Runs dispatch h (publicCall r (lit "toLocaleString") recv args) z out ↔
        ArrayPublic.observe r fn (locale dispatch r recv) h z out :=
  TypedPublic.all_methods ins (by decide) run_locale

/-- The original length is fixed before separator conversion. Each
visit in the trace uses its own current heap. -/
theorem joined :
    Runs δ h (TypedFn.join r recv sep) z (.ok value) ↔
      ∃ first w next text parts, validate δ recv h first (.ok w) ∧
        delimiter δ r sep first next (.ok text) ∧
        ArrayJoin.Trace (ArrayJoin.visit δ r w.obj none []) 0 w.length next z parts none ∧
        ∃ s : JSString, s.val = List.intercalate text.val (parts.map Subtype.val) ∧
          value = .string s := by
  change run δ _ _ _ _ ↔ _
  rw [run_join]
  simp only [join,followed_ok,ArrayJoin.result_ok]
  constructor
  · rintro ⟨_,_,checked,_,_,converted,_,trace,answer⟩
    exact ⟨_,_,_,_,_,checked,converted,trace,answer⟩
  · rintro ⟨_,_,_,_,_,checked,converted,trace,answer⟩
    exact ⟨_,_,checked,_,_,converted,_,trace,answer⟩

theorem join_error :
    Runs δ h (TypedFn.join r recv sep) z (.error err) ↔
    validate δ recv h z (.error err) ∨
      ∃ m w, validate δ recv h m (.ok w) ∧
        (delimiter δ r sep m z (.error err) ∨
          ∃ f text, delimiter δ r sep m f (.ok text) ∧
            ArrayJoin.stopped δ r w.obj w.length text none f z err) := by
  change run δ _ _ _ _ ↔ _
  simp only [run_join,join,followed_error,ArrayJoin.result_error]

theorem localized :
    Runs δ h (TypedFn.toLocaleString r recv) z (.ok value) ↔
    ∃ m w, validate δ recv h m (.ok w) ∧
      ∃ parts, ArrayJoin.Trace (ArrayJoin.visit δ r w.obj (some (key "toLocaleString")) [])
        0 w.length m z parts none ∧
      ∃ s : JSString,
        s.val = List.intercalate r.localizedListSeparator.val (parts.map Subtype.val) ∧
          value = .string s := by
  change run δ _ _ _ _ ↔ _
  simp only [run_locale,locale,followed_ok,ArrayJoin.result_ok]

theorem locale_error :
    Runs δ h (TypedFn.toLocaleString r recv) z (.error err) ↔
    validate δ recv h z (.error err) ∨
      ∃ m w, validate δ recv h m (.ok w) ∧
        ArrayJoin.stopped δ r w.obj w.length r.localizedListSeparator
          (some (key "toLocaleString")) m z err := by
  change run δ _ _ _ _ ↔ _
  simp only [run_locale,locale,followed_error,ArrayJoin.result_error]

end Ecma262.Runtime.TypedJoin
