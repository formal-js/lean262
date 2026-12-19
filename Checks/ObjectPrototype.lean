import Ecma262.Runtime.ObjectPrototype.Proxy
import Ecma262.Runtime.ObjectPrototype.Boundary

namespace Checks.ObjectPrototype

open Ecma262 Runtime ReferenceRecords Runtime.ObjectPrototype
open ProxyAudit (revoker cleared)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option «Sort».Policy}
local notation "dispatch" => ecmaDispatch initial opts host policy

def p : ObjectId := ⟨1⟩
def g : ObjectId := ⟨2⟩
def t : ObjectId := ⟨3⟩
def u : ObjectId := ⟨4⟩
def o : ObjectId := ⟨5⟩

def empty : Heap := {objects := fun _ => none, envs := fun _ => none}
def proxy : Cell := {base := Ordinary.create none, flavor := .proxy (some (t,u))}
def handler : Cell :=
  {base := (Ordinary.create none).put (key "get") ⟨.accessor (some g) none,false,true⟩}
def array (r : Realm) (v : Value) : Cell :=
  {base := (arrayBase (some r.arrayProto) 0).put (.sym r.tagSymbol) ⟨.data v true,true,true⟩,
   flavor := .array}
def holder (r : Realm) : Cell :=
  {base := ((Ordinary.create none).put toStringKey ⟨.data (.object g) true,true,true⟩).put
    (.sym r.options.toPrimitiveSymbol) ⟨.data (.object g) true,true,true⟩}

def setup (r : Realm) (v : Value) :=
  ((((empty.set t (array r v)).set u handler).set p proxy).set g (revoker r p)).set o (holder r)

def fired (r : Realm) (v : Value) := cleared (setup r v) g p (revoker r p) proxy

theorem live (v : Value) : (setup r v).objects g = some (revoker r p) := rfl
theorem present (v : Value) : (setup r v).objects p = some proxy := rfl
theorem handled (v : Value) : (setup r v).objects u = some handler := rfl
theorem target (v : Value) : (setup r v).objects t = some (array r v) := rfl
theorem keyed (v : Value) : (setup r v).objects o = some (holder r) := rfl

theorem calls (v : Value) (f : Heap) (out : Outcome Value) :
    (Runs dispatch (setup r v) (ObjectProto.stringify r (.object p)) f out ↔
      render (choose proxy true v) (fired r v) f out) ∧
    (Runs dispatch (fired r v) (ObjectProto.stringify r (.object p)) f out ↔
      f = fired r v ∧ out = .error (.fault .typeError)) := by
  have prop : (array r v).base.own (.sym r.tagSymbol) = some ⟨.data v true,true,true⟩ := by
    simp [array,Ordinary.put]
  exact revoking_array (present v) (t := t) (u := u) rfl rfl (handled v) rfl rfl
    (g := g) (setter := none) (e := false) (b := true) rfl (live v) (by decide)
    (target v) rfl rfl prop

/-- An object-valued @@toStringTag is ignored, even though its
@@toPrimitive would be callable. Looking up the tag revokes the proxy. -/
theorem first_then_revoked :
    Runs dispatch (setup r (.object o)) (ObjectProto.stringify r (.object p))
      (fired r (.object o)) (.ok (.string (lit "[object Array]"))) ∧
    Runs dispatch (fired r (.object o)) (ObjectProto.stringify r (.object p))
      (fired r (.object o)) (.error (.fault .typeError)) :=
  ⟨(calls ..).1.mpr ⟨rfl,lit "[object Array]",rfl,rfl⟩, (calls ..).2.mpr ⟨rfl,rfl⟩⟩

def odd : JSString := ⟨[0xd800,0,0xdc00],by decide⟩

/-- Unpaired surrogates and NUL all survive the concatenation. -/
theorem string_override :
    Runs dispatch (setup r (.string odd)) (ObjectProto.stringify r (.object p))
      (fired r (.string odd)) (.ok (.string
        ⟨[91,111,98,106,101,99,116,32,0xd800,0,0xdc00,93],by decide⟩)) :=
  (calls ..).1.mpr ⟨rfl,_,rfl,rfl⟩

theorem key_before_null :
    Runs dispatch (setup r .null) (ObjectProto.hasOwn r .null (.object o))
      (fired r .null) (.error (.fault .typeError)) := by
  have own : (holder r).base.own (.sym r.options.toPrimitiveSymbol) =
      some ⟨.data (.object g) true,true,true⟩ := by simp [holder,Ordinary.put]
  change run _ _ _ _ _
  rw [run_hasOwn,nullish (.inl rfl)]
  exact .inl ⟨_,revoke_key (keyed _) rfl rfl own (live _) (present _) (by decide),rfl⟩

/-- Inspecting the descriptor leaves this revoking getter untouched. -/
theorem nonenumerable :
    Runs dispatch (setup r .null) (ObjectProto.hasOwn r (.object u) (keyValue (key "get")))
      (setup r .null) (.ok (.boolean true)) ∧
    Runs dispatch (setup r .null)
      (ObjectProto.propertyIsEnumerable r (.object u) (keyValue (key "get")))
      (setup r .null) (.ok (.boolean false)) := by
  have own := Conventions.method_iff.mp (ProxyAudit.plain_property (initial := initial)
    (opts := opts) (host := host) (policy := policy) (handled (r := r) .null)
    rfl rfl (key "get")).run
  change run _ _ _ _ _ ∧ run _ _ _ _ _
  rw [run_hasOwn,run_enumerable,own_key,own_key]
  exact ⟨.inl ⟨_,own,rfl⟩,.inl ⟨_,own,rfl⟩⟩

/-- toLocaleString performs Invoke and returns its result unchanged.
A callable toString may return undefined after arbitrary effects. -/
theorem revoking_locale :
    Runs dispatch (setup r .null) (ObjectProto.localeString r (.object o))
      (fired r .null) (.ok .undefined) := by
  have prop : (holder r).base.own toStringKey = some ⟨.data (.object g) true,true,true⟩ := rfl
  change run _ _ _ _ _
  rw [run_locale,locale_iff]
  refine .inl ⟨setup r .null,o,⟨rfl,rfl⟩,.inl ⟨_,.object g,
    Conventions.method_iff.mp (ProxyAudit.exact_data (keyed _) ⟨rfl,fun _ => rfl⟩ prop _).run,?_⟩⟩
  rw [←run_call,run]
  exact (ProxyAudit.first_call (live _) rfl rfl rfl (present _) (by decide) _ _).run

def boxed (r : Realm) : Cell :=
  {base := (Ordinary.create (some r.stringProto)).put lengthKey
    ⟨.data (.number (Number.ofInt 3)) false,false,false⟩, flavor := .string odd}

theorem boxed_string :
    Runs dispatch empty (ObjectProto.valueOf r (.string odd))
      (empty.set o (boxed r)) (.ok (.object o)) := by
  change run _ _ _ _ _
  rw [Runtime.ObjectPrototype.run_value,Runtime.ObjectPrototype.value_ok]
  exact ⟨o,⟨o,rfl,rfl,rfl⟩,rfl⟩

theorem primitive_short_circuit :
    Runs dispatch empty (ObjectProto.isPrototypeOf r .null (.string odd)) empty
      (.ok (.boolean false)) :=
  (non_object (by intro h; cases h)).mpr ⟨rfl,rfl⟩

def chain := ((empty.set t {base := Ordinary.create none}).set u
    {base := Ordinary.create (some t)}).set o {base := Ordinary.create (some u)}

theorem two_steps :
    Runs dispatch chain (ObjectProto.isPrototypeOf r (.object t) (.object o)) chain
      (.ok (.boolean true)) := by
  change run _ _ _ _ _
  rw [run_prototype,prototype_ok]
  have step1 : method dispatch o .getProto chain chain (.ok (some u)) :=
    ⟨{base := Ordinary.create (some u)},.done (some u),rfl,rfl,.done⟩
  have step2 : method dispatch u .getProto chain chain (.ok (some t)) :=
    ⟨{base := Ordinary.create (some t)},.done (some t),rfl,rfl,.done⟩
  exact ⟨chain,t,⟨rfl,rfl⟩,true,.through step1 (by decide) (.hit step2),rfl⟩

/-- Presence tests include slots which have not yet been initialized.
The order of the list of allocated slots is immaterial. -/
example : ObjectProto.builtinTag
    (ordinaryWithSlots none ["DateValue","StringData","NumberData","BooleanData"])
    false = lit "Boolean" := rfl
example : ObjectProto.builtinTag
    (ordinaryWithSlots none ["BooleanData","ErrorData"]) false = lit "Error" := rfl
example : ObjectProto.builtinTag
    (ordinaryWithSlots none ["StringData","NumberData"]) false = lit "Number" := rfl
example : ObjectProto.builtinTag
    (ordinaryWithSlots none ["DateValue","StringData"]) false = lit "String" := rfl
example : ObjectProto.builtinTag
    (ordinaryWithSlots none ["RegExpMatcher","DateValue"]) false = lit "Date" := rfl
example : ObjectProto.builtinTag
    (ordinaryWithSlots none ["ErrorData","ParameterMap"]) false = lit "Arguments" := rfl

end Checks.ObjectPrototype
