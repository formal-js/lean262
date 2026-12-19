module

public import Ecma262.Runtime.RegExpExecAudit.Interior
public import Ecma262.Runtime.RegExpExecAudit.Bare
public import Ecma262.Runtime.ProxyAudit.Access

@[expose] public section

namespace Ecma262.Runtime.RegExpExecAudit
open ReferenceRecords RegExpReplaceAudit
open OperatorsAudit (coercion run_coercion)
open CallAudit (followed_assoc)
open SubstitutionAudit (str)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200

variable {δ : Dispatch} {initial r owner : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj fn id : ObjectId} {c : Cell}
    {h mid f : Heap} {recv arg v : Value} {s : JSString} {err : Abrupt} {args : List Value}
    {out : Outcome Value} {slots : RegExp.Slots} {i : Nat}
local notation "dispatch" => ecmaDispatch initial opts host policy

open RegExpInstances (allocated install reset afterInit afterAlloc)
open RegExp (Slots matchAt)
open Grammar
open RegExpPublic (Installed Link)
open PromiseAudit (Code)

namespace Interior
def empty (b : Bool) : Parse (RegExp.PatternGrammar.config b true true 0) .Pattern
    (RegExp.PatternGrammar.arguments true false true) [] := by
  cases b <;>
    iterate 3 refine Derivation.call (part := []) (ts := []) (r := ⟨[],_,.always⟩) (.head _) (by simp) ?_ rfl .done
  all_goals exact .done

def pattern (b : Bool) := root (empty b)
def flags : JSString := lit "gu"
def input : JSString := ⟨[0xD83D,0xDE00],by decide⟩
def data (b : Bool) : Slots := ⟨JSString.empty,flags,pattern b,b⟩

theorem parsed (r : Realm) : RegExpInstances.Parsed r JSString.empty flags (some (pattern r.browser)) := by
  change RegExp.ParsePattern r.browser [] true false (some (pattern r.browser))
  cases r.browser <;>
    refine ⟨0,empty _,RegExp.PatternGrammar.ordered_recursively _ ?_,rfl,rfl,rfl⟩
  all_goals
    simp only [empty,RegExp.PatternGrammar.ordered]
    repeat' first | apply And.intro | exact True.intro | exact fun h => Bool.noConfusion h

/-- lastIndex 1 lies inside the surrogate pair. The generated empty
Pattern matches at input index zero, and the reported start is the start
of the pair. -/
theorem inside (b : Bool) :
    matchAt (data b) input 1 = some (some ⟨0,[]⟩) ∧
    first input (data b) 1 = .hit 1 ⟨0,[]⟩ ∧ (data b).start input 1 = 0 := by
  have m : matchAt (data b) input 1 = some (some ⟨0,[]⟩) := by cases b <;> rfl
  refine ⟨m,?_,by cases b <;> rfl⟩
  rw [first,dite_eq_right (by decide),m]

def built (r : Realm) (h : Heap) (o : ObjectId) : Heap :=
  afterInit (afterAlloc h o r.regExpProto) o
    (install (allocated r.regExpProto) r JSString.empty flags (pattern r.browser)) true

def ready (r : Realm) : Cell :=
  reset (install (allocated r.regExpProto) r JSString.empty flags (pattern r.browser))

def positioned (r : Realm) (h : Heap) (o : ObjectId) : Heap :=
  (built r h o).set o (update (ready r) (.ofInt 1))

theorem prototype (ok : Installed r h) :
    Runs dispatch h (getPrototypeFromConstructor r r.regExpConstructor Realm.regExpProto)
      h (.ok r.regExpProto) := by
  obtain ⟨_,live,_,kind,_⟩ := ok.ctor.live
  have prop := ok.forward
  simp only [StandardObjects.own,live,Option.bind_some,StandardObjects.Attributes.data] at prop
  have read : TemplateAudit.Exact dispatch h (get r.regExpConstructor (key "prototype"))
      h (.object r.regExpProto) := by
    apply ProxyAudit.exact_data live _ prop
    simp [ecmaDispatch,runtimeDispatch,kind,builtinBody,ordinaryBody]
  exact Runs.bind_normal read.run .done

theorem at_one (ok : Installed r h) (fresh : h.objects obj = none) :
    Runs dispatch h (regExpCreate r (.string JSString.empty) (.string flags))
      (built r h obj) (.ok obj) ∧
    Runs dispatch (built r h obj) (setLastIndex obj 1) (positioned r h obj) (.ok ()) ∧
    Data (positioned r h obj) obj (update (ready r) (.ofInt 1)) (.number (.ofInt 1)) true := by
  have methods : RegExpInstances.OrdinaryMethods dispatch :=
    RegExpInstances.ecma initial opts host policy
  have read : Data (built r h obj) obj (ready r) (.number .zero) true :=
    ⟨Heap.get_set ..,rfl,rfl,rfl⟩
  refine ⟨RegExpInstances.create methods (prototype ok) fresh (by decide) (parsed r),?_,
    ⟨Heap.get_set ..,rfl,rfl,rfl⟩⟩
  change run dispatch _ _ _ _
  rw [run_set,read.store methods]
  exact ⟨rfl,rfl⟩

theorem retains (fresh : h.objects obj = none) {op : Builtin} (code : Code r h fn op) :
    Code r (positioned r h obj) fn op := by
  obtain ⟨c,found,shape⟩ := code.live
  have diff : fn ≠ obj := by rintro rfl; rw [found] at fresh; contradiction
  refine ⟨c,?_,shape⟩
  simp only [positioned,built,afterInit,ite_true,afterAlloc,Heap.get_other _ _ _ _ diff,found]

/-- The receiver after the successful match, with lastIndex 0. -/
def rewound (r : Realm) (h : Heap) (o : ObjectId) : Heap :=
  Bare.recorded (positioned r h o) o (update (ready r) (.ofInt 1)) (data r.browser) 0

/-- new RegExp("", "gu"), lastIndex = 1, then exec on one surrogate
pair. The generated empty Pattern matches at input index zero. The draft
sets lastIndex to GetStringIndex of that input index (spec.html line
39912), so exec returns an empty match at index 0 and stores lastIndex 0.
The result is determined apart from the fresh array identity. -/
theorem public_inside (ok : Installed r h) (fresh : h.objects obj = none) :
    ∃ fn, Link r h .exec fn ∧
      Runs dispatch h (regExpCreate r (.string JSString.empty) (.string flags))
        (built r h obj) (.ok obj) ∧
      Runs dispatch (built r h obj) (setLastIndex obj 1) (positioned r h obj) (.ok ()) ∧
      ∀ final out, Runs dispatch (positioned r h obj)
        (call (.object fn) (.object obj) [.string input]) final out ↔
        ∃ arr, (rewound r h obj).objects arr = none ∧
          final = Bare.filled r input 0 0 (rewound r h obj) arr ∧ out = .ok (.object arr) := by
  obtain ⟨fn,link⟩ := ok.members .exec rfl
  obtain ⟨made,write,live⟩ := at_one (initial := initial) (opts := opts)
    (host := host) (policy := policy) ok fresh
  refine ⟨fn,link,made,write,fun final out => ?_⟩
  have bare : Bare.NoCaptures (data r.browser).pattern := by
    cases r.browser <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,hit,start⟩ := inside r.browser
  have go := Bare.public_hit (initial := initial) (opts := opts) (host := host)
    (policy := policy) (i := 1) (retains fresh link.code) live (by decide)
    (slots := data r.browser) rfl bare rfl (by rw [start]; decide) hit
    (f := final) (out := out)
  rw [start] at go
  exact go

end Interior
end Ecma262.Runtime.RegExpExecAudit
