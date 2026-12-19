import Ecma262.Runtime.StringAudit.Statics
import Ecma262.Runtime.StringAudit.Raw

namespace Checks.StringAudit
open Ecma262 Ecma262.Runtime Ecma262.Runtime.StringAudit
open Ecma262.Runtime.ReferenceRecords (run)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r caller : Realm} {δ : Dispatch} {h f : Heap} {fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}

local notation "dispatch" => ecmaDispatch caller opts host policy

private def broken : JSString := ⟨[56320,55357,56832,55296,65,55296],by decide⟩
private def repaired : JSString := ⟨[65533,55357,56832,65533,65,65533],by decide⟩

theorem repair_direct (r : Realm) (args : List Value) :
    stringMethod r .toWellFormed (.string broken) args = .done (.string repaired) ∧
    stringMethod r .isWellFormed (.string broken) args = .done (.boolean false) ∧
    stringMethod r .isWellFormed (.string repaired) args = .done (.boolean true) :=
  ⟨rfl,rfl,rfl⟩

theorem repair_public (live : (Role.method .toWellFormed).Spec r h fn) (args : List Value)
    {out : Outcome Value} :
    Runs dispatch h (call (.object fn) (.string broken) args) f out ↔
      f = h ∧ out = .ok (.string repaired) := repair_result live.installed broken args

theorem indexes (r : Realm) :
    stringMethod r .«at» (.string broken) [.number (.unaryMinus .one)] =
      .done (.string ⟨[55296],by decide⟩) ∧
    stringMethod r .codePointAt (.string broken) [.number .one] =
      .done (.number (.ofInt 128512)) ∧
    stringMethod r .codePointAt (.string broken) [.number (.ofInt 2)] =
      .done (.number (.ofInt 56832)) ∧
    stringMethod r .charCodeAt (.string broken) [.number .one] =
      .done (.number (.ofInt 55357)) := ⟨rfl,rfl,rfl,rfl⟩

theorem cuts (r : Realm) :
    stringMethod r .slice (.string broken) [.number .one,.number (.ofInt 2)] =
      .done (.string ⟨[55357],by decide⟩) ∧
    stringMethod r .slice (.string broken) [.number (.ofInt 2),.number .one] =
      .done (.string JSString.empty) ∧
    stringMethod r .substring (.string broken) [.number (.ofInt 2),.number .one] =
      .done (.string ⟨[55357],by decide⟩) := ⟨rfl,rfl,rfl⟩

theorem split_order (r : Realm) (sym : SymbolId) :
    stringMethod r .split (.string broken) [.symbol sym,.number (.ofInt 0)] =
      .raise .typeError := rfl

theorem split_units :
    (StringFn.splitText broken JSString.empty 3).map Subtype.val = [[56320],[55357],[56832]] ∧
    StringFn.splitText JSString.empty JSString.empty 2 = [] ∧
    StringFn.splitText JSString.empty (lit "a") 2 = [JSString.empty] := ⟨rfl,rfl,rfl⟩

private theorem step {s sep : JSString} {start i : Nat}
    (hit : JSString.indexOf s sep start = some i) :
    StringFn.matchPositions s sep start =
      i :: StringFn.matchPositions s sep (i + max 1 sep.val.length) := by
  rw [StringFn.matchPositions,hit]

private theorem stop {s sep : JSString} {start : Nat}
    (miss : JSString.indexOf s sep start = none) :
    StringFn.matchPositions s sep start = [] := by
  rw [StringFn.matchPositions,miss]

theorem separators :
    StringFn.splitText (lit "aaaaa") (lit "aa") 4 = [lit "",lit "",lit "a"] ∧
    StringFn.splitText (lit "aaaa") (lit "aa") 4 = [lit "",lit "",lit ""] ∧
    StringFn.splitText (lit "a,b,c") (lit ",") 2 = [lit "a",lit "b"] := by
  refine ⟨?_,?_,?_⟩
  · rw [split_nonempty _ _ (by decide),
        step (show JSString.indexOf (lit "aaaaa") (lit "aa") 0 = some 0 from rfl),
        step (show JSString.indexOf (lit "aaaaa") (lit "aa") (0+max 1 (lit "aa").val.length) = some 2 from rfl),
        stop (show JSString.indexOf (lit "aaaaa") (lit "aa") (2+max 1 (lit "aa").val.length) = none from rfl)]
    rfl
  · rw [split_nonempty _ _ (by decide),
        step (show JSString.indexOf (lit "aaaa") (lit "aa") 0 = some 0 from rfl),
        step (show JSString.indexOf (lit "aaaa") (lit "aa") (0+max 1 (lit "aa").val.length) = some 2 from rfl),
        stop (show JSString.indexOf (lit "aaaa") (lit "aa") (2+max 1 (lit "aa").val.length) = none from rfl)]
    rfl
  · rw [split_nonempty _ _ (by decide),
        step (show JSString.indexOf (lit "a,b,c") (lit ",") 0 = some 1 from rfl),
        step (show JSString.indexOf (lit "a,b,c") (lit ",") (1+max 1 (lit ",").val.length) = some 3 from rfl),
        stop (show JSString.indexOf (lit "a,b,c") (lit ",") (3+max 1 (lit ",").val.length) = none from rfl)]
    rfl

theorem no_fill (r : Realm) (sym : SymbolId) :
    Runs δ h (stringMethod r .padStart (.string broken) [.number (.ofInt 1),.symbol sym]) h
      (.ok (.string broken)) := by
  change run δ (StringFn.pad r (.string broken) (.number (.ofInt 1)) (.symbol sym) .start) _ _ _
  rw [run_pad,padding]
  exact .inl ⟨h,broken,.inl ⟨h,(),⟨rfl,rfl⟩,rfl,rfl⟩,.inl ⟨h,.finite 1,⟨rfl,rfl⟩,rfl,rfl⟩⟩

theorem truncated_pair (r : Realm) :
    Runs δ h (stringMethod r .padEnd (.string (lit "a"))
      [.number (.ofInt 2),.string ⟨[55357,56832],by decide⟩]) h
      (.ok (.string ⟨[97,55357],by decide⟩)) := by
  let pair : JSString := ⟨[55357,56832],by decide⟩
  change run δ (StringFn.pad r (.string (lit "a")) (.number (.ofInt 2)) (.string pair) .«end») _ _ _
  rw [run_pad,padding]
  refine .inl ⟨h,lit "a",.inl ⟨h,(),⟨rfl,rfl⟩,rfl,rfl⟩,.inl ⟨h,.finite 2,⟨rfl,rfl⟩,?_⟩⟩
  refine .inl ⟨h,pair,⟨rfl,rfl⟩,?_⟩
  exact SubstitutionAudit.rendered_iff.mpr ⟨rfl,⟨[97,55357],by decide⟩,by decide +revert,rfl⟩

theorem too_large (live : (Role.method .«repeat»).Spec r h fn) :
    ¬∃ f out, Runs dispatch h
      (call (.object fn) (.string (lit "xx")) [.number (.ofInt (2^52 : Nat))]) f out := by
  rw [repeat_exists live.installed (lit "xx") (2^52) (by decide)]
  change ¬2 * 2^52 < (2^53 : Nat)
  decide

theorem still_fits (live : (Role.method .«repeat»).Spec r h fn) :
    ∃ f out, Runs dispatch h
      (call (.object fn) (.string (lit "x")) [.number (.ofInt (2^53-1 : Nat))]) f out := by
  rw [repeat_exists live.installed (lit "x") (2^53-1) (by decide)]
  change 1 * (2^53-1) < (2^53 : Nat)
  decide

theorem infinite_count (live : (Role.method .«repeat»).Spec r h fn)
    (sign : Bool) (s : JSString) {err : ObjectId} (fresh : h.objects err = none) :
    Runs dispatch h (call (.object fn) (.string s) [.number (.inf sign)])
      (h.set err (errorCell (r.errorProto (.native .rangeError)))) (.error (.thrown (.object err))) := by
  apply (live.call_iff _ _).mpr
  have fail : Runs dispatch (PromiseAudit.entered r fn h)
      (.raise .rangeError : Program Value) (PromiseAudit.entered r fn h) (.error (.fault .rangeError)) :=
    .done
  exact withContext_restores _ h _ _ _ _ (fail.expose_fault r fresh)

theorem matchAll_override (r : Realm) (h : Heap) (distinct : r.matchSymbol ≠ r.matchAllSymbol) :
    let start := Protocol.exampleHeap r h (.matcher .matchAll)
    Runs dispatch start (call (.object ⟨0⟩) (.symbol r.iteratorSymbol) [.object ⟨1⟩,.undefined])
      start (.ok (.boolean false)) :=
  Protocol.example_run r h (.matcher .matchAll) r.iteratorSymbol .undefined (fun _ => distinct)

theorem split_override (r : Realm) (h : Heap) :
    let start := Protocol.exampleHeap r h .splitter
    Runs dispatch start (call (.object ⟨0⟩) (.symbol r.matchSymbol)
      [.object ⟨1⟩,.symbol r.splitSymbol]) start (.ok (.boolean false)) :=
  Protocol.example_run r h .splitter r.matchSymbol (.symbol r.splitSymbol) (by simp [Protocol.checked])

theorem pair_from_two (r : Realm) :
    Runs δ h (stringStatic r .fromCodePoint [.number (.ofInt 55357),.number (.ofInt 56832)]) h
      (.ok (.string ⟨[55357,56832],by decide⟩)) := by
  exact .step (.string (us := [55357,56832]) (by decide)) .done

theorem checked_first (r : Realm) (sym : SymbolId) :
    stringStatic r .fromCodePoint [.number (.ofInt 0x110000),.symbol sym] = .raise .rangeError ∧
    stringStatic r .fromCodePoint [.symbol sym,.number (.ofInt 0x110000)] = .raise .typeError :=
  ⟨rfl,rfl⟩

end Checks.StringAudit
