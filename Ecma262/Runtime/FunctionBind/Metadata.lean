module

public import Ecma262.Runtime.FunctionBind.Length
public import Ecma262.Runtime.FunctionPrototype.Public
public import Ecma262.Runtime.JSONStringProof.Quote

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.FunctionBind
open StandardObjects ReferenceRecords

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2200

variable {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {h final : Heap} {obj target : ObjectId} {boundThis : Value} {before : List Value}
  {p : Option ObjectId} {ctor : Bool} {c : Cell} {len : Number} {text : JSString}
local notation "dispatch" => ecmaDispatch r opts host policy

def put (c : Cell) (k : Key) (v : Value) := {c with base := c.base.put k (metadata v)}
def sized (c : Cell) (n : Number) := put c lengthKey (.number n)
def named (c : Cell) (s : JSString) := put c (key "name") (.string s)

def descriptor (v : Value) : Descriptor :=
  ⟨.data (some v) (some false),some false,some true⟩

theorem define_iff {k : Key} {v : Value} (live : h.objects obj = some c)
    (bound : c.flavor = .bound target boundThis before)
    (plain : c.typedArray = none) (ext : c.base.extensible = true) (absent : c.base.own k = none) :
    Runs dispatch h (definePropertyOrThrow obj k (descriptor v)) final out ↔
      final = h.set obj (put c k v) ∧ out = .ok () := by
  have route : (dispatch).body h.contexts obj c (.defineOwn k (descriptor v)) =
      some (saveChange obj c (true,(put c k v).base)) := by
    simp [ecmaDispatch,runtimeDispatch,plain,objectDispatch,bound,boundBody,ordinaryBody,
      Ordinary.defineOwnProperty,Descriptor.validate,absent,ext,descriptor]
    rfl
  have update : TemplateAudit.Exact dispatch h (invoke obj (.defineOwn k (descriptor v)))
      (h.set obj (put c k v)) true := by
    intro z result
    rw [StringInstances.invoke_iff live route]
    exact ArrayInstances.save_iff live _
  simp only [definePropertyOrThrow,checkSuccess,Bind.bind,ProxyAudit.exact_bind update]
  exact ArrayInstances.done_iff

theorem length_written (live : h.objects obj = some (fresh p ctor target boundThis before)) :
    run dispatch (setFunctionLength obj len) h =
      success () (h.set obj (sized (fresh p ctor target boundThis before) len)) := by
  funext z out
  exact propext (define_iff live (target := target) (boundThis := boundThis)
    (before := before) (k := lengthKey) (v := .number len) rfl rfl rfl rfl)

def rawName : Value → JSString
  | .string s => s
  | _ => JSString.empty

def prefixed (s : JSString) : Units := (lit "bound").val ++ [32] ++ s.val

theorem prefix_length (s : JSString) : (prefixed s).length = 6 + s.val.length := by
  simp only [prefixed,List.length_append]
  rfl

private theorem join {δ : Dispatch} {us : Units} {next : JSString → Program α} :
    Runs δ h (Program.bind (buildString us) next) final out ↔
      ∃ name : JSString, name.val = us ∧ Runs δ h (next name) final out := by
  rw [Conventions.question_iff]
  simp only [JSON.Quote.build_iff]
  constructor
  · rintro (⟨_,_,⟨rfl,_,eq⟩,go⟩|⟨_,⟨_,_,bad⟩,_⟩)
    · cases eq; exact ⟨_,rfl,go⟩
    · contradiction
  · rintro ⟨name,rfl,go⟩
    exact .inl ⟨_,_,⟨rfl,name.property,rfl⟩,go⟩

theorem name_written (live : h.objects obj = some (sized (fresh p ctor target boundThis before) len)) :
    Runs dispatch h (setFunctionName obj (.inl (.str text)) (some (lit "bound"))) final out ↔
      ∃ s : JSString, s.val = prefixed text ∧
        final = h.set obj (named (sized (fresh p ctor target boundThis before) len) s) ∧
        out = .ok () := by
  unfold setFunctionName
  simp only [functionName,Bind.bind,pure,Program.bind,Program.done]
  rw [join]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [CollectionKeys.Methods.read_at live]
  exact define_iff live (target := target) (boundThis := boundThis)
    (before := before) (k := key "name") (v := .string s) rfl rfl rfl rfl

theorem long_name {δ : Dispatch} (large : 2^53 ≤ 6 + text.val.length) :
    ¬ Runs δ h (setFunctionName obj (.inl (.str text)) (some (lit "bound"))) final out := by
  unfold setFunctionName
  simp only [functionName,Bind.bind,pure,Program.bind,Program.done]
  rw [join]
  rintro ⟨s,eq,_⟩
  have size := s.property
  change s.val = prefixed text at eq
  rw [eq,prefix_length] at size
  omega

theorem metadata (p : Option ObjectId) (ctor : Bool) (target : ObjectId) (boundThis : Value)
    (before : List Value) (len : Number) (s : JSString) :
    let c := named (sized (fresh p ctor target boundThis before) len) s
    c.flavor = .bound target boundThis before ∧ c.base.prototype = p ∧ c.callable = true ∧
    c.constructor = ctor ∧ c.base.extensible = true ∧ c.base.order = [lengthKey,key "name"] ∧
    c.base.own lengthKey = some (StandardObjects.metadata (.number len)) ∧
    c.base.own (key "name") = some (StandardObjects.metadata (.string s)) ∧
    c.base.own (key "prototype") = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ecma262.Runtime.FunctionBind
