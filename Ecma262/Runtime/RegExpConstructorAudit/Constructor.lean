module

public import Ecma262.Runtime.RegExpConstructorAudit.Initialize

@[expose] public section

namespace Ecma262.Runtime.RegExpConstructorAudit
open ReferenceRecords
open RegExpInstances (OrdinaryMethods)
open RegExpReplaceAudit (readKey)
open ArgumentAudit (expectObject run_object_required)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {δ : Dispatch} {r : Realm} {active obj : ObjectId} {pattern flags : Value}
  {target : Option ObjectId} {yes : Bool}

def identify (δ : Dispatch) (r : Realm) : Value → Effect Bool
  | .object x => SubstitutionAudit.regexp δ r x
  | _ => success false

theorem run_identify : run δ (isRegExp r pattern) = identify δ r pattern := by
  cases pattern <;> first | exact run_done _ | exact SubstitutionAudit.run_regexp

/-- Even a falsy @@match cannot suppress the check for actual internal
slots. In the unbranded branch only, observe source and (unless overridden)
flags, which can be accessor calls on different versions of the same object. -/
def inputs (δ : Dispatch) (pattern flags : Value) (yes : Bool) : Effect (Value × Value) :=
  match pattern with
  | .object o =>
    followed (objectSlot o) fun cell =>
    if cell.regExpMatcher then
      let src := (cell.regExp.map fun rx => Value.string rx.source).getD .undefined
      let mods := (cell.regExp.map fun rx => Value.string rx.flags).getD .undefined
      success (src, if flags == .undefined then mods else flags)
    else if yes then
      followed (readKey δ o (key "source")) fun src =>
      followed (if flags == .undefined then readKey δ o (key "flags") else success flags)
        fun mods => success (src,mods)
    else success (pattern,flags)
  | _ => success (pattern,flags)

theorem run_inputs : run δ (regExpArguments pattern flags yes false) =
    inputs δ pattern flags yes := by
  cases pattern <;> try exact run_done _
  simp only [regExpArguments,inputs,Runtime.get,readKey,Bind.bind,pure,run_bind,run_read,
    run_done,run_if,run_invoke,Bool.false_and,Bool.false_eq_true,ite_false]
  cases (flags == Value.undefined) <;> rfl

def create (δ : Dispatch) (r : Realm) (nt : ObjectId) (pattern flags : Value)
    (yes : Bool) : Effect ObjectId :=
  followed (inputs δ pattern flags yes) fun actual =>
  followed (reserve δ r nt) fun obj =>
  initialise δ r obj actual.1 actual.2

/-- Only a function call (not even Reflect.construct with the active
function as explicit new target) tests constructor identity. -/
def constructor (δ : Dispatch) (r : Realm) (active : ObjectId) (target : Option ObjectId)
    (pattern flags : Value) : Effect ObjectId :=
  followed (identify δ r pattern) fun yes =>
  let rest := create δ r (target.getD active) pattern flags yes
  if target.isNone && yes && flags == .undefined then
    followed (expectObject pattern) fun obj =>
    followed (readKey δ obj (key "constructor")) fun ctor =>
    if ctor == .object active then success obj else rest
  else rest

theorem run_constructor (ordinary : OrdinaryMethods δ) :
    run δ (regExpConstructor r active target pattern flags) =
      constructor δ r active target pattern flags := by
  simp only [regExpConstructor,constructor,create,readKey,Runtime.get,Bind.bind,pure,
    run_bind,run_identify,run_if,run_object_required,run_invoke,run_done,run_inputs,
    run_allocated ordinary,run_initialise]

/-- A constructor target suppresses the entire identity test, so even
a throwing constructor getter on the pattern cannot interfere here. -/
theorem construct (nt : ObjectId) :
    constructor δ r active (some nt) pattern flags =
      followed (identify δ r pattern) (create δ r nt pattern flags) := rfl

theorem explicit (other : flags ≠ .undefined) :
    constructor δ r active none pattern flags =
      followed (identify δ r pattern) (create δ r active pattern flags) := by
  simp [constructor,other]

theorem branded {h : Heap} {c : Cell} {slot : RegExp.Slots}
    (live : h.objects obj = some c) (saved : c.regExp = some slot) (yes : Bool) :
    inputs δ (.object obj) flags yes h =
      success (.string slot.source,if flags == .undefined then .string slot.flags else flags) h := by
  funext f out
  apply propext
  have tagged : c.regExpMatcher = true := by simp [Cell.regExpMatcher,saved]
  constructor
  · rintro (⟨_,_,⟨cell,seen,rfl,eq⟩,finish⟩|⟨_,⟨_,_,_,eq⟩,_⟩)
    · rw [live] at seen
      cases seen
      cases eq
      simpa only [tagged,ite_true,saved,Option.map_some,Option.getD_some] using finish
    · contradiction
  · intro result
    refine .inl ⟨_,c,⟨c,live,rfl,rfl⟩,?_⟩
    simpa only [tagged,ite_true,saved,Option.map_some,Option.getD_some] using result

end Ecma262.Runtime.RegExpConstructorAudit
