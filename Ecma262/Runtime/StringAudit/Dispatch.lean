module

public import Ecma262.Runtime.StringAudit.Layout
public import Ecma262.Runtime.StringAudit.Access
public import Ecma262.Runtime.StringAudit.Order
public import Ecma262.Runtime.StringAudit.Split
public import Ecma262.Runtime.PromiseAudit.States.Control

@[expose] public section

namespace Ecma262.Runtime.StringAudit
open ReferenceRecords
open PromiseAudit (entered active Code)
open PromiseAudit.States (active_normal)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

variable {r caller : Realm} {δ : Dispatch} {h f : Heap} {fn : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {role : Role} {recv : Value} {args : List Value}

theorem split_size {n : Nat} {limit : Value}
    (converted : splitLimit δ r limit h f (.ok n)) (s sep : JSString) (arg : Value) :
    (splitItems s sep arg n).length ≤ n ∧ n < 2^32 := by
  constructor
  · unfold splitItems
    split
    · exact Nat.zero_le _
    split
    · exact Nat.pos_of_ne_zero (by assumption)
    · exact split_bound s sep n
  · unfold splitLimit at converted
    split at converted
    · obtain ⟨_,eq⟩ := converted
      cases eq
      decide
    · rcases converted with ⟨_,u,_,_,eq⟩|⟨_,_,eq⟩
      · cases eq
        exact u.bits.isLt
      · cases eq

/-- One schedule of observable effects for each of the ordinary String
methods. The argument list may contain any ECMAScript values, including
objects with effectful coercion, property access and call behaviour. -/
def effects (δ : Dispatch) (r : Realm) (m : StringMethod) (recv : Value) (args : List Value) :
    Effect Value :=
  let a := argument args 0
  let b := argument args 1
  match m with
  | .«at» => indexed δ r recv a true .undefined unit
  | .charAt => indexed δ r recv a false (.string JSString.empty) unit
  | .charCodeAt => indexed δ r recv a false (.number .nan) unitCode
  | .codePointAt => indexed δ r recv a false .undefined pointCode
  | .concat => followed (text δ r recv) fun s => concatenated δ r s args
  | .endsWith => predicate δ r recv a b true ends
  | .includes => predicate δ r recv a b false (fun s needle i => (JSString.indexOf s needle i).isSome)
  | .indexOf => forwardIndex δ r recv a b
  | .isWellFormed => followed (text δ r recv) fun s => success (.boolean (UTF16.wellFormed s))
  | .lastIndexOf => reverseIndex δ r recv a b
  | .padEnd => padding δ r recv a b .«end»
  | .padStart => padding δ r recv a b .start
  | .«repeat» => repeated δ r recv a
  | .replace => SubstitutionAudit.algorithm δ r recv a b false
  | .replaceAll => SubstitutionAudit.algorithm δ r recv a b true
  | .slice => sectionOf δ r recv a b true
  | .split => split δ r recv a b
  | .startsWith => predicate δ r recv a b false JSString.matchAt
  | .substring => sectionOf δ r recv a b false
  | .toString | .valueOf => stringData recv
  | .toWellFormed => followed (text δ r recv) fun s => success (.string (UTF16.toWellFormed s))
  | .trim => followed (text δ r recv) fun s => SubstitutionAudit.rendered (trimmed s .both)
  | .trimEnd => followed (text δ r recv) fun s => SubstitutionAudit.rendered (trimmed s .«end»)
  | .trimStart => followed (text δ r recv) fun s => SubstitutionAudit.rendered (trimmed s .start)

theorem run_method (m : StringMethod) :
    run δ (stringMethod r m recv args) = effects δ r m recv args := by
  cases m with
  | «at» => exact run_at
  | charAt => exact run_charAt
  | charCodeAt => exact run_charCodeAt
  | codePointAt => exact run_codePointAt
  | concat => exact run_concat _
  | endsWith => exact run_ends
  | includes => exact run_includes
  | indexOf => exact run_index
  | isWellFormed => exact run_isWellFormed
  | lastIndexOf => exact run_last
  | padEnd | padStart => exact run_pad
  | «repeat» => exact run_repeat
  | replace | replaceAll => exact SubstitutionAudit.run_replace
  | slice => exact run_slice
  | split => exact run_split
  | startsWith => exact run_starts
  | substring => exact run_substring
  | toString | valueOf => exact run_this
  | toWellFormed => exact run_toWellFormed
  | trim | trimEnd | trimStart => exact run_trim _

def Role.program (r : Realm) (role : Role) (recv : Value) (args : List Value) : Program Value :=
  let a := argument args 0
  match role with
  | .ctor => stringConstructor r none args
  | .staticOp op => stringStatic r op args
  | .method op => stringMethod r op recv args
  | .pattern op => stringPattern r op recv a
  | .compare => localeCompare r recv args
  | .normalize => Runtime.normalize r recv a
  | .lower => toLowerCase r recv
  | .upper => toUpperCase r recv
  | .localeLower => toLocaleLowerCase r recv args
  | .localeUpper => toLocaleUpperCase r recv args
  | .iterator => ClosureIterators.stringIter r recv
  | .next => ClosureIterators.next r .string recv
  | .legacy op => legacyStringMethod r op recv args

theorem Role.entry (role : Role) :
    builtinCall r fn role.code recv args opts = role.program r recv args := by
  cases role <;> rfl

def Role.behavior (δ : Dispatch) (r : Realm) (role : Role) (recv : Value)
    (args : List Value) : Effect Value :=
  match role with
  | .method m => effects δ r m recv args
  | .pattern op => StringAudit.pattern δ r op recv (argument args 0)
  | other => run δ (other.program r recv args)

theorem Role.runs (role : Role) : run δ (role.program r recv args) =
    role.behavior δ r recv args := by
  cases role with
  | method m => exact run_method m
  | pattern op => exact run_pattern
  | _ => rfl


theorem Role.Spec.installed (live : role.Spec r h fn) : Code r h fn role.code := by
  obtain ⟨_,_,c,found,owner,tag,yes,_⟩ := live
  exact ⟨c,found,tag,owner,yes⟩

/-- This covers arbitrary completions, including a thrown object and
the materialization of a TypeError in the builtin's own realm. -/
theorem Role.Spec.call_iff (live : role.Spec r h fn) (recv : Value) (args : List Value)
    {out : Outcome Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
      Runs (ecmaDispatch caller opts host policy) h (active r fn (role.program r recv args)) f out := by
  rw [live.installed.call_iff,role.entry]

theorem Role.Spec.normal (live : role.Spec r h fn) (recv : Value) (args : List Value)
    {v : Value} :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f (.ok v) ↔
      ∃ last, role.behavior (ecmaDispatch caller opts host policy) r recv args
        (entered r fn h) last (.ok v) ∧ f = {last with contexts := h.contexts} := by
  rw [live.call_iff,active_normal,←role.runs]
  rfl

theorem Role.Spec.fault (live : role.Spec r h fn) {last : Heap} {err : ObjectId} {fault : Fault}
    (bad : role.behavior (ecmaDispatch caller opts host policy) r recv args (entered r fn h)
      last (.error (.fault fault))) (fresh : last.objects err = none) :
    Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args)
      {last.set err (errorCell (r.errorProto (.native fault))) with contexts := h.contexts}
      (.error (.thrown (.object err))) := by
  apply (live.call_iff _ _).mpr
  rw [←role.runs] at bad
  exact withContext_restores _ h _ _ _ _ (Runs.expose_fault r bad fresh)

theorem Record.calls (checked : Record r h) (role : Role) (enabled : role.enabled r = true) :
    ∃ fn, StandardObjects.own h (role.target r) (role.slot r) =
      some (StandardObjects.Attributes.data {} (.object fn)) ∧
      ∀ (recv : Value) (args : List Value) (f : Heap) (out : Outcome Value),
        Runs (ecmaDispatch caller opts host policy) h (call (.object fn) recv args) f out ↔
        Runs (ecmaDispatch caller opts host policy) h
          (active r fn (role.program r recv args)) f out := by
  obtain ⟨fn,live⟩ := checked.functions role enabled
  exact ⟨fn,live.1,fun recv args _ _ => live.call_iff recv args⟩

theorem method_nullish (m : StringMethod) (r : Realm) (args : List Value) :
    stringMethod r m .null args = .raise .typeError ∧
    stringMethod r m .undefined args = .raise .typeError := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem pattern_nullish (op : StringPatternMethod) (r : Realm) (arg : Value) :
    stringPattern r op .null arg = .raise .typeError ∧
    stringPattern r op .undefined arg = .raise .typeError := ⟨rfl,rfl⟩

end Ecma262.Runtime.StringAudit
