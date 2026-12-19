module

public import Ecma262.Runtime.RegExpSplitAudit.Result

@[expose] public section

namespace Ecma262.Runtime.RegExpSplitAudit
open ReferenceRecords RegExpSymbolFn
open RegExpReplaceAudit (readKey execute)
open WeakConstructors (enter)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {δ : Dispatch} {r initial : Realm} {obj a fn : ObjectId} {h m z : Heap}
  {i dest limit len : Nat} {o : Outcome Unit} {s : JSString}
  {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {args : List Value} {recv bound : Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

/-- The cap never asks for a capture key beyond the snapshot. This
includes the saturated zero-capture case of a result having length 0. -/
theorem capture_key_bound (size : len < 2^53) (space : dest < limit) (small : limit < 2^32)
    (member : i < amount dest limit (len-1)) :
    1 + i < len ∧ 1 + i < 2^53 ∧ dest+i < 2^32-1 := by
  rw [amount,ite_eq_left space] at member
  omega

theorem transfer_iff (safe : i < 2^53) :
    transfer δ obj a i dest h z o ↔
      ∃ k, Index.Spelling k i ∧
        followed (readKey δ obj k) (push δ a dest) h z o := by
  rw [transfer,←ArrayMoves.run_index (δ := δ),RegExpReplaceAudit.run_decimal safe
    (fun _ _ => false)]
  constructor
  · rintro (⟨_,_,⟨rfl,k,eq,format⟩,go⟩ | ⟨_,⟨_,_,eq,_⟩,_⟩)
    · cases eq
      exact ⟨_,format,go⟩
    · cases eq
  · rintro ⟨k,format,go⟩
    exact .inl ⟨h,k,⟨rfl,k,rfl,format⟩,go⟩

/-- Even the largest legal searchIndex is exactly represented as a Number.
At EOF the algorithm writes the remaining substring without setting lastIndex. -/
theorem search_index {st : SplitState} (active : st.search < s.val.length) :
    Index.At (Number.ofInt st.search) st.search ∧
      (StringFn.interval s st.lastEnd st.search).val.length = st.search-st.lastEnd := by
  have repr := Index.at_ofInt st.search (Nat.lt_trans active s.property)
  exact ⟨repr, StringAudit.interval_length s (Nat.le_of_lt active)⟩

/-- Empty input invokes RegExpExec just once and never assigns lastIndex.
An actual match yields no entries. A miss writes exactly the empty string. -/
theorem empty_input {splitter : ObjectId} {unicode : Bool} (positive : 0 < limit) :
    atLimit δ r splitter a JSString.empty unicode limit =
      followed (execute δ r splitter JSString.empty) fun
        | some _ => success (.object a)
        | none => followed (ArrayMoves.update δ a
            (.defineOwn (key "0") (dataDescriptor (.string JSString.empty))))
            fun _ => success (.object a) := by
  rw [atLimit,ite_eq_right (Nat.ne_of_gt positive),ite_eq_left (show JSString.empty.val.isEmpty = true from rfl)]
  congr 1
  funext reply
  cases reply <;> rfl

/-- Looking up the inherited method in a checked realm and invoking
String.prototype.split. Both builtin activations are restored on return
or throw. No coercion of the String receiver or limit precedes the hook. -/
theorem from_string (strings : StringAudit.Record r h) (regexp : Installed r h)
    (reg : Inherits r h obj) (input : recv.requireObjectCoercible = .ok ()) :
    ∃ outer inner, StringAudit.Role.Spec r h (.method .split) outer ∧ Link r h inner ∧
      ∀ z out, Runs dispatch h (call (.object outer) recv [.object obj,bound]) z out ↔
        ArrayPublic.observe r outer
          (ArrayPublic.observe r inner (algorithm dispatch r (.object obj) recv bound)) h z out := by
  obtain ⟨outer,code⟩ := strings.functions (.method .split) rfl
  obtain ⟨inner,link⟩ := regexp
  exact ⟨outer,inner,code,link,fun _ _ => public_handoff code link reg input⟩

/-- A public success always returns a freshly allocated array reference.
Every output write is within the converted limit. The descriptor claim
uses preservation by the other effects of this particular call. -/
theorem public_result {v : Value} (link : Link r h fn)
    (ran : Runs dispatch h (call (.object fn) recv args) z (.ok v)) :
    ∃ (a : ObjectId) (start mid : Heap) (limit : Nat) (vs : List Value) (gaps : List (Heap × Heap)),
      v = .object a ∧ start.objects a = none ∧
      StringAudit.splitLimit dispatch r (argument args 1)
        (start.set a (ArrayInstances.initial r 0)) mid (.ok limit) ∧
      limit < 2^32 ∧ vs.length ≤ limit ∧
      (Kept a gaps → ∃ b, z.objects a = some b ∧
        StandardConstructors.Array.Contents r.arrayProto vs.length vs b) ∧
      ∃ last, z = {last with contexts := h.contexts} ∧
        Writes dispatch r a 0 (start.set a (ArrayInstances.initial r 0)) vs.length last vs gaps := by
  obtain ⟨last,ok,rfl⟩ := link.call_iff.mp ran
  obtain ⟨_,start,mid,limit,vs,gaps,eq,alloc,converted,small,le,log,dense⟩ :=
    result (TemplateAudit.ecma initial opts host policy) ok
  exact ⟨_,start,mid,limit,vs,gaps,eq,alloc,converted,small,le,dense,last,rfl,log⟩

end Ecma262.Runtime.RegExpSplitAudit
