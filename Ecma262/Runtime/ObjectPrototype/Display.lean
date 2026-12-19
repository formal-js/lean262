module

public import Ecma262.Runtime.ObjectPrototype.Probe
public import Ecma262.Runtime.ObjectPrototype.Tags
public import Ecma262.Runtime.ProxyAudit.Revocation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ObjectPrototype
open ReferenceRecords
open TemplateAudit (concatenate joined)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {r base : Realm} {recv tag : Value} {h m f : Heap}
    {o : ObjectId} {c : Cell} {a : Bool} {err : Abrupt} {out : Outcome Value}
    {text label : JSString} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy}

def units (s : JSString) : Units := literalUnits "[object " ++ s.val ++ [93]

def render (s : JSString) : Effect Value :=
  fun h f out => f = h ∧ ∃ text : JSString, text.val = units s ∧ out = .ok (.string text)

theorem units_length (s : JSString) : (units s).length = s.val.length + 9 := by
  have pre : (literalUnits "[object ").length = 8 := by decide
  simp only [units,List.length_append,pre,List.length_cons,List.length_nil]
  omega

theorem fits : (∃ out, render label h f out) ↔ f = h ∧ label.val.length + 9 < 2^53 := by
  rw [←units_length]
  constructor
  · rintro ⟨_,eq,s,units,_⟩
    exact ⟨eq,units ▸ s.property⟩
  · rintro ⟨eq,bound⟩
    exact ⟨_,eq,⟨_,bound⟩,rfl,rfl⟩

theorem overflow (tooLong : 2^53 ≤ label.val.length + 9) : ¬render label h f out :=
  fun result => Nat.not_lt.mpr tooLong (fits.mp ⟨_,result⟩).2

private theorem render_eq (s : JSString) :
    followed (concatenate (units s)) (fun t => success (Value.string t)) = render s := by
  funext h f out
  exact propext (by simp only [followed,concatenate,success,render]; grind)

def choose (c : Cell) (array : Bool) : Value → JSString
  | .string s => s
  | _ => fallback c array

/-- The result of IsArray selects the first branch of builtinTag.
The cell supplying the remaining slots is read once, prior to the
Get of @@toStringTag. Only a String returned by Get overrides it. -/
def inspect (δ : Dispatch) (r : Realm) (o : ObjectId) : Effect Value :=
  followed (method δ o .isArray) fun array =>
  followed (objectSlot o) fun c =>
  followed (method δ o (.get (.sym r.tagSymbol) (.object o))) fun tag =>
    render (choose c array tag)

def display (δ : Dispatch) (r : Realm) : Value → Effect Value
  | .undefined => success (.string (lit "[object Undefined]"))
  | .null => success (.string (lit "[object Null]"))
  | recv => followed (objectFor r recv) (inspect δ r)

theorem run_display :
    run δ (ObjectProto.stringify r recv) = display δ r recv := by
  by_cases u : recv = .undefined
  · subst recv; exact run_done _
  by_cases n : recv = .null
  · subst recv; exact run_done _
  have regular : display δ r recv = followed (objectFor r recv) (inspect δ r) := by
    cases recv <;> first | contradiction | rfl
  rw [regular]
  simp only [ObjectProto.stringify,ite_eq_right u,ite_eq_right n,Bind.bind,pure,
    run_bind,run_object,isArray,run_invoke,run_read,Runtime.get,joined,run_done,
    builtin]
  apply congrArg (followed _)
  funext o
  apply congrArg (followed _)
  funext array
  apply congrArg (followed _)
  funext c
  apply congrArg (followed _)
  funext tag
  cases tag <;> exact render_eq _

theorem object_display :
    Runs δ h (ObjectProto.stringify r (.object o)) f out ↔ inspect δ r o h f out := by
  change run δ _ _ _ _ ↔ _
  simp only [run_display,display,objectFor,followed_success]

theorem inspect_ok :
    inspect δ r o h f (.ok result) ↔
      ∃ mid array, method δ o .isArray h mid (.ok array) ∧
      ∃ c, mid.objects o = some c ∧
      ∃ tag, method δ o (.get (.sym r.tagSymbol) (.object o)) mid f (.ok tag) ∧
      ∃ text : JSString, text.val = units (choose c array tag) ∧ result = .string text := by
  simp only [inspect,followed_ok,objectSlot,render,Except.ok.injEq]
  constructor
  · rintro ⟨_,_,arr,_,_,⟨_,seen,rfl,eq⟩,_,_,get,rfl,text,us,answer⟩
    subst_vars
    exact ⟨_,_,arr,_,seen,_,get,text,us,rfl⟩
  · rintro ⟨_,_,arr,c,seen,_,get,text,us,answer⟩
    exact ⟨_,_,arr,_,c,⟨_,seen,rfl,rfl⟩,_,_,get,rfl,text,us,answer⟩

theorem inspect_error :
    inspect δ r o h f (.error err) ↔
      method δ o .isArray h f (.error err) ∨
      ∃ mid array, method δ o .isArray h mid (.ok array) ∧
      ∃ c, mid.objects o = some c ∧
        method δ o (.get (.sym r.tagSymbol) (.object o)) mid f (.error err) := by
  simp only [inspect,followed_error,objectSlot,render]
  grind

/-- A determinate IsArray prefix leaves exactly one potentially
effectful Get. No property access occurs on a failed IsArray. -/
theorem after_array (arr : ∀ m result, method δ o .isArray h m result ↔
    m = h ∧ result = .ok a) (found : h.objects o = some c) :
    inspect δ r o h f out ↔
      followed (method δ o (.get (.sym r.tagSymbol) (.object o)))
        (fun tag => render (choose c a tag)) h f out := by
  simp only [inspect,followed,arr,objectSlot]
  grind

theorem no_lookup (failed : ∀ m result, method δ o .isArray h m result ↔
    m = h ∧ result = .error err) :
    inspect δ r o h f out ↔ f = h ∧ out = .error err := by
  simp [inspect,followed,failed]
  grind

theorem revoked (found : h.objects o = some c) (tag : c.flavor = .proxy none)
    (none : c.typedArray = Option.none) :
    Runs (ecmaDispatch base opts host policy) h (ObjectProto.stringify r (.object o)) f out ↔
      f = h ∧ out = .error (.fault .typeError) := by
  rw [object_display]
  apply no_lookup
  intro m result
  rw [←run_invoke,run]
  exact ProxyAudit.post_array found tag none

theorem tag_overrides (read : method δ o (.get (.sym r.tagSymbol) (.object o)) m f
    (.ok (.string text))) (arr : method δ o .isArray h m (.ok a))
    (found : m.objects o = some c) (fits : text.val.length + 9 < 2^53) :
    let result : JSString := ⟨units text,by rwa [units_length]⟩
    Runs δ h (ObjectProto.stringify r (.object o)) f (.ok (.string result)) := by
  rw [object_display,inspect_ok]
  exact ⟨_,_,arr,c,found,_,read,_,rfl,rfl⟩

end Ecma262.Runtime.ObjectPrototype
