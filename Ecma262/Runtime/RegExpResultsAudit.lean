module

public import Ecma262.Runtime.RegExpResultsAudit.Aliasing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.RegExpResultsAudit
open RegExp (MatchRecord MatchResult)
open RegExpInstances (OrdinaryMethods)
open DestructuringAudit.Fresh (Ready data)
open PatternAudit.Output (put)
open TemplateAudit (Arrays Exact)
open RegExpResults
set_option exponentiation.threshold 2200
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {δ : Dispatch} {initial r : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {obj arr id fn : ObjectId} {c : Cell}
    {root h mid f : Heap} {s : JSString} {v : Value} {n i j t : Nat}
    {groups : Option ObjectId} {has : Bool} {k : Key}
local notation "dispatch" => ecmaDispatch initial opts host policy

open ReferenceRecords
open RegExpReplaceAudit (needsIndex)
open RegExpExecAudit (first Data exec_string effect save settle update project)
open RegExpExecAudit.Bare (recorded)
open RegExpExecAudit.Reentry (back)
open WeakConstructors (enter)
open PromiseAudit (Code)
variable {slots : RegExp.Slots} {ns : List Name} {m : MatchResult} {out : Outcome Value}

def MatchAt (s : JSString) (slots : RegExp.Slots) (i j : Nat) (m : MatchResult) : Prop :=
  first s slots (if needsIndex slots then i else 0) = .hit j m

def execOutput (r : Realm) (s : JSString) (j : Nat) (m : MatchResult)
    (slots : RegExp.Slots) (ns : List Name) :=
  produce r s j m slots.pattern ns (slots.flags.val.contains 100)

private theorem saved (read : Data h obj c v true) (ordinary : OrdinaryMethods δ)
    {o : Outcome Unit} :
    save δ obj slots t h f o ↔ f = recorded h obj c slots t ∧ o = .ok () := by
  unfold save recorded
  split
  · rw [read.store ordinary,ite_eq_left rfl]
  · rfl

theorem raw_iff (ordinary : OrdinaryMethods δ) (arrays : Arrays δ)
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (layout : Layout s slots.pattern m ns)
    (hit : MatchAt s slots i j m) :
    effect δ r .exec (.object obj) (.string s) h f out ↔
      (slots.start s j ≤ m.stop ∧ m.stop ≤ s.val.length) ∧
        ∃ a, execOutput r s (slots.start s j) m slots ns (recorded h obj c slots m.stop) f a ∧
          out = .ok (.object a) := by
  unfold MatchAt at hit
  rw [exec_string read.found found]
  simp only [followed,read.numeric_exec ordinary small found,hit,settle,saved read ordinary,
    run,layout.result_iff ordinary arrays,success]
  simp [and_assoc,project,execOutput]
  intro _ _
  constructor
  · rintro ⟨_,_,⟨_,a,made,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨a,made,rfl⟩
  · rintro ⟨a,made,rfl⟩
    exact ⟨_,_,⟨_,a,made,rfl,rfl⟩,rfl,rfl⟩

/-- Exact public execution for any successful first matcher answer.
The output heap is obtained from concrete assignments and fresh allocations
only. The array reports the start index of the hit, which never follows
its end (RegExpExecAudit.first_ordered). Non-writable lastIndex is treated
separately by RegExpExecAudit.Data.frozen_public. -/
theorem public_iff (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (layout : Layout s slots.pattern m ns)
    (hit : MatchAt s slots i j m) :
    Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out ↔
      (slots.start s j ≤ m.stop ∧ m.stop ≤ s.val.length) ∧
        ∃ z a, execOutput r s (slots.start s j) m slots ns (recorded (enter h r fn) obj c slots m.stop) z a ∧
          f = back z h.contexts ∧ out = .ok (.object a) := by
  have live : Data (enter h r fn) obj c (.number (.ofInt i)) true :=
    ⟨read.found,read.ordinary,read.plain,read.desc⟩
  rw [RegExpExecAudit.public_iff (op := .exec) entry]
  change ArrayPublic.observe r fn (effect dispatch r .exec (.object obj) (.string s)) h f out ↔ _
  cases out <;> simp only [ArrayPublic.observe,raw_iff (RegExpInstances.ecma initial opts host policy)
    (TemplateAudit.ecma initial opts host policy) live small found layout hit,reduceCtorEq,and_false,
    exists_false,false_and]
  constructor
  · rintro ⟨z,⟨range,a,made,eq⟩,restore⟩
    exact ⟨range,z,a,made,restore,eq⟩
  · rintro ⟨range,z,a,made,restore,eq⟩
    exact ⟨z,⟨range,a,made,eq⟩,restore⟩

/-- The receiver has its exact post-match lastIndex. All other
pre-existing cells are unchanged. Both the allocated array and any
groups dictionary are fresh. -/
theorem public_exists (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (layout : Layout s slots.pattern m ns)
    (hit : MatchAt s slots i j m) (range : slots.start s j ≤ m.stop ∧ m.stop ≤ s.val.length)
    (space : Room h) :
    ∃ f a, Runs dispatch h (call (.object fn) (.object obj) [.string s]) f (.ok (.object a)) ∧
      Published (recorded h obj c slots m.stop) (m.captures.length+1) f a ∧
      f.objects obj = some (if needsIndex slots then RegExpExecAudit.update c (.ofInt m.stop) else c) ∧
      Room f := by
  let start := recorded (enter h r fn) obj c slots m.stop
  have equal : start.objects = (recorded h obj c slots m.stop).objects := by
    unfold start recorded;split <;> rfl
  have room : Room start := by
    rw [show Room start ↔ Room (recorded h obj c slots m.stop) by
      exact ⟨fun s => ⟨by rw [←equal];exact s.next⟩,fun s => ⟨by rw [equal];exact s.next⟩⟩]
    unfold recorded
    split
    · exact space.write _ _
    · exact space
  have build := layout.build (h := start) (r := r) (d := slots.flags.val.contains 100)
    (RegExpInstances.ecma initial opts host policy) (TemplateAudit.ecma initial opts host policy) range
  obtain ⟨z,a,made,more⟩ := build.exists_run room
  obtain ⟨g,post⟩ := build.holds z a made
  have here : start.objects obj = some (if needsIndex slots then RegExpExecAudit.update c (.ofInt m.stop) else c) := by
    unfold start recorded
    split
    · exact Heap.get_set ..
    · exact read.found
  refine ⟨back z h.contexts,a,(public_iff entry read small found layout hit).mpr
    ⟨range,z,a,made,rfl,rfl⟩,⟨g,?_,?_,post.ready,?_⟩,post.frame here,⟨more.next⟩⟩
  · intro o b old
    exact post.frame (equal.symm ▸ old)
  · rw [←equal]; exact post.fresh
  · intro y e
    obtain ⟨free,other⟩ := post.group e
    exact ⟨by rw [←equal];exact free,other⟩

/-- For a first hit (including a later hit after advancing), the only
whole-match domain check is the order of the reported start and the end.
The concrete matcher supplies the upper bound and all capture ranges. -/
theorem executable_iff (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots)
    (valid : RegExp.validPattern slots.annexB slots.pattern)
    (names : resultCaptureNames slots.pattern = some ns)
    (named : ∀ x, some x ∈ ns → slots.pattern.contains .GroupName = true)
    (unique : (participating m.captures ns).Nodup)
    (hit : MatchAt s slots i j m) (space : Room h) :
    (∃ f out, Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out) ↔
      slots.start s j ≤ m.stop := by
  have pos := (RegExpExecAudit.first_hit hit).2.2.1
  have layout := Layout.of_hit pos valid names named unique
  obtain ⟨run⟩ := PatternAudit.hit pos
  constructor
  · rintro ⟨_,_,go⟩
    exact ((public_iff entry read small found layout hit).mp go).1.1
  · intro ordered
    obtain ⟨_,_,go,_⟩ := public_exists (initial := initial) (opts := opts) (host := host)
      (policy := policy) entry read small found layout hit ⟨ordered,run.endBound⟩ space
    exact ⟨_,_,go⟩


/-- Every first hit has a public execution, including a lastIndex inside
a surrogate pair. -/
theorem executable (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots)
    (valid : RegExp.validPattern slots.annexB slots.pattern)
    (names : resultCaptureNames slots.pattern = some ns)
    (named : ∀ x, some x ∈ ns → slots.pattern.contains .GroupName = true)
    (unique : (participating m.captures ns).Nodup)
    (hit : MatchAt s slots i j m) (space : Room h) :
    ∃ f out, Runs dispatch h (call (.object fn) (.object obj) [.string s]) f out :=
  (executable_iff (initial := initial) (opts := opts) (host := host) (policy := policy)
    entry read small found valid names named unique hit space).mpr
    (RegExpExecAudit.first_ordered hit)

/-- A participating named capture in a public d-flag result. The
source occurrence i is zero-based in the list of captures. Its pair
appears at array index i+1, and the named route via indices.groups
leads to the very same object after every later write and stack reset. -/
theorem public_alias (entry : Code r h fn (.regExpMethod .exec))
    (read : Data h obj c (.number (.ofInt i)) true) (small : i < 2^53)
    (found : c.regExp = some slots) (layout : Layout s slots.pattern m ns)
    (hit : MatchAt s slots i j m) (d : slots.flags.val.contains 100 = true)
    {index : Nat} {name : JSString} {pair : MatchRecord}
    (capt : m.captures[index]? = some (some pair)) (label : ns[index]? = some (some name))
    (run : Runs dispatch h (call (.object fn) (.object obj) [.string s]) f (.ok (.object arr))) :
    NamedPair r f arr index name pair := by
  obtain ⟨range,z,a,made,rfl,eq⟩ := (public_iff entry read small found layout hit).mp run
  cases eq
  have has := layout.valid.names name (List.mem_of_getElem? label)
  obtain ⟨legal,caps,names⟩ := layout.valid.layout (seen := []) (by simp)
  unfold execOutput produce at made
  rw [d,has] at made
  rw [has] at legal
  rw [←caps,List.getElem?_map] at capt
  rw [←names,List.getElem?_map] at label
  cases atRow : (rows [] m.captures ns)[index]? with
  | none => rw [atRow] at capt;contradiction
  | some row =>
    rw [atRow] at capt label
    have result := named_pair legal range made atRow
      (Option.some.inj capt) (Option.some.inj label)
    obtain ⟨id,g,p,field,dict,a⟩ := result
    exact ⟨id,g,p,field,dict,a.numeric,a.named,a.pair,a.apart⟩

end Ecma262.Runtime.RegExpResultsAudit
