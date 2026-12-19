module

public import Ecma262.Runtime.RegExpEscapeAudit.Recovery
public import Ecma262.Runtime.RegExpPublic.Members
public import Ecma262.Runtime.RegExpMatchAllAudit.Public

@[expose] public section

namespace Ecma262.Runtime.RegExpEscapeAudit
open ReferenceRecords RegExpPublic StandardObjects
open TemplateAudit (Exact concatenate joined)
open ArrayPublic (observe)
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

variable {δ : Dispatch} {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {fn : ObjectId} {v recv : Value}
    {args : List Value} {s t : JSString} {out : Outcome Value}
local notation "dispatch" => ecmaDispatch caller opts host policy

def result (s : JSString) : Effect Value :=
  fun h f out => f = h ∧ ∃ t : JSString, t.val = RegExp.escape s ∧ out = .ok (.string t)

def effect : Value → Effect Value
  | .string s => result s
  | _ => ReferenceRecords.failure .typeError

theorem run_escape : run δ (regExpEscape v) = effect v := by
  cases v <;> try exact run_raise _
  simp only [regExpEscape,effect,Bind.bind,pure,run_bind,joined,run_done]
  funext h f out
  exact propext (by simp only [followed,concatenate,success,result]; grind)

def publicCall (r : Realm) (recv : Value) (args : List Value) : Program Value := do
  call (← get r.regExpConstructor (key "escape")) recv args

theorem lookup (live : Installed r h) (link : Link r h .escape fn) :
    Exact dispatch h (get r.regExpConstructor (key "escape")) h (.object fn) := by
  obtain ⟨c,found,_,flavor,_⟩ := live.ctor.live
  have desc : own h r.regExpConstructor (key "escape") = some (Attributes.data {} (.object fn)) :=
    link.1
  simp only [own,found,Option.bind_some] at desc
  apply ProxyAudit.exact_data found _ desc
  simp [ecmaDispatch,runtimeDispatch,flavor,builtinBody,ordinaryBody]

/-- Dynamic Get on the actual constructor, followed by Call in the
function's own realm. No argument conversion occurs. -/
theorem installed (live : Installed r h) :
    ∃ fn, Link r h .escape fn ∧ ∀ recv args f out,
      Runs dispatch h (publicCall r recv args) f out ↔
        observe r fn (effect (argument args 0)) h f out := by
  obtain ⟨fn,link⟩ := live.members .escape rfl
  refine ⟨fn,link,fun recv args f out => ?_⟩
  exact (ProxyAudit.exact_bind (k := fun g => call g recv args) (lookup live link)).trans
    (RegExpMatchAllAudit.observed (op := .escape) link.code run_escape)

theorem string (live : Installed r h) (arg : argument args 0 = .string s) :
    Runs dispatch h (publicCall r recv args) f out ↔ result s h f out := by
  obtain ⟨fn,_,bridge⟩ := installed (caller := caller) (opts := opts) (host := host)
    (policy := policy) live
  rw [bridge,arg,effect]
  cases out with
  | ok v =>
    simp only [observe,result]
    constructor
    · rintro ⟨_,⟨rfl,found⟩,rfl⟩; exact ⟨rfl,found⟩
    · rintro ⟨rfl,found⟩; exact ⟨_,⟨rfl,found⟩,rfl⟩
  | error => simp [observe,result]

theorem public_spelling (live : Installed r h) (c : Grammar.Config) :
    Runs dispatch h (publicCall r recv (.string s :: args)) f out ↔
      f = h ∧ ∃ t : JSString, Spells c true (UTF16.stringToCodePoints s) t.val ∧
        out = .ok (.string t) := by
  rw [string (s := s) live rfl]
  simp only [result,escape_iff,eq_comm]

/-- A missing argument, a primitive other than a string or any object,
including boxed strings and proxies, allocates the realm's TypeError. -/
theorem rejected (live : Installed r h) (bad : (argument args 0).kind ≠ .string) :
    Runs dispatch h (publicCall r recv args) f out ↔
      ∃ id, h.objects id = none ∧ f = h.set id (errorCell (r.errorProto (.native .typeError))) ∧
        out = .error (.thrown (.object id)) := by
  obtain ⟨fn,_,bridge⟩ := installed (caller := caller) (opts := opts) (host := host)
    (policy := policy) live
  have no : effect (argument args 0) = ReferenceRecords.failure .typeError := by
    generalize argument args 0 = x at bad ⊢
    cases x <;> first | rfl | exact False.elim (bad rfl)
  rw [bridge,no]
  cases out with
  | ok v => simp [observe,ReferenceRecords.failure]
  | error e =>
    constructor
    · rintro ⟨_,_,_,⟨rfl,reason⟩,pub,rfl⟩
      cases reason
      obtain ⟨id,free,rfl,rfl⟩ := pub
      exact ⟨id,free,rfl,rfl⟩
    · rintro ⟨id,free,rfl,eq⟩
      cases eq
      exact ⟨_,_,_,⟨rfl,rfl⟩,⟨id,free,rfl,rfl⟩,rfl⟩

theorem completes (live : Installed r h) :
    (∃ f out, Runs dispatch h (publicCall r recv (.string s :: args)) f out) ↔
      (RegExp.escape s).length < 2^53 := by
  simp only [string (s := s) live (show argument (.string s :: args) 0 = .string s from rfl)]
  constructor
  · rintro ⟨_,_,_,t,eq,_⟩; rw [←eq]; exact t.property
  · intro small; exact ⟨_,_,rfl,⟨_,small⟩,rfl,rfl⟩

theorem success_iff (live : Installed r h) :
    Runs dispatch h (publicCall r recv (.string s :: args)) f (.ok (.string t)) ↔
      f = h ∧ t.val = RegExp.escape s := by
  rw [string (s := s) live rfl]
  simp [result]

theorem returns (live : Installed r h)
    (got : Runs dispatch h (publicCall r recv (.string s :: args)) f (.ok (.string t))) :
    f = h ∧ UTF16.wellFormed t = true ∧ recover t.val = some s.val ∧
      s.val.length ≤ t.val.length ∧ t.val.length ≤ s.val.length * 6 := by
  obtain ⟨rfl,eq⟩ := (success_iff live).mp got
  refine ⟨rfl,well_formed eq,?_,?_⟩
  · rw [eq,recovered]
  · rw [eq]; exact size s

end Ecma262.Runtime.RegExpEscapeAudit
