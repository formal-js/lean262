module

public import Ecma262.Runtime.GeneratorAudit.RoundTrip

@[expose] public section

namespace Ecma262.Runtime.GeneratorAudit
open ReferenceRecords
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {opts : ScriptSyntax.Options} {host : Host}
    {policy : Option Sort.Policy} {op : GeneratorMethod} {v recv : Value}
    {h f : Heap} {g : ObjectId} {c : Cell} {s : GeneratorSlots}
    {brand : Option JSString} {input out : Outcome Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

open GeneratorFunctions (Family)
open Enumeration (hasDone)
open PromiseAudit (Code)
variable {owner : Realm} {ctx : ExecutionContext} {proto id last : ObjectId}

/-- Allocate a generator from a closure, look up two methods from an
installed (possibly different) realm, apply both through real public
calls, restore the caller after every execution, and keep the first
result intact. The pair ranges over next-next, next-return and next-throw.
The first supplied argument list is arbitrary and gets ignored. -/
theorem roundTrip (layout : Family r h false) (top : h.contexts.head? = some ctx)
    (unused : h.objects g = none) (vacant : h.generators g = none)
    (firstFree : h.objects id = none) (secondFree : h.objects last = none)
    (diff : id ≠ g) (other : last ≠ g) (separate : last ≠ id)
    (op : GeneratorMethod) (args : List Value) (a b : Value) (proto : ObjectId) :
    ∃ next after made mid final out,
      link r h .next next ∧ link r h op after ∧
      Runs dispatch h (createIteratorFromClosure (echo ctx.realm a) none proto) made (.ok g) ∧
      Runs dispatch made (call (.object next) (.object g) args) mid (.ok (.object id)) ∧
      Runs dispatch mid (call (.object after) (.object g) [b]) final out ∧
      mid.contexts = h.contexts ∧ final.contexts = h.contexts ∧
      parked mid g proto ctx.realm ∧ exhausted final g proto ∧
      mid.objects id = some (hasDone ctx.realm a false) ∧
      final.objects id = some (hasDone ctx.realm a false) ∧ terminalResult r op b last final out := by
  obtain ⟨next,firstCode⟩ := lookup layout .next
  obtain ⟨after,secondCode⟩ := lookup layout op
  let made := installedFrame h g proto none {base := .create none} ctx (echo ctx.realm a)
  have create : Runs dispatch h (createIteratorFromClosure (echo ctx.realm a) none proto)
      made (.ok g) := (creation ..).mpr ⟨ctx,g,top,unused,vacant,rfl,rfl⟩
  have same (i : ObjectId) (ne : i ≠ g) : made.objects i = h.objects i := Heap.get_other _ _ _ _ ne
  have code {f op} (known : link r h op f) : Code r made f (.generatorMethod false op) := by
    obtain ⟨_,found,props⟩ := known.2.live
    have ne : f ≠ g := by rintro rfl; rw [unused] at found; contradiction
    exact ⟨_,(same _ ne).trans found,props⟩
  obtain ⟨mid,step,paused,stack,seen,retain⟩ := start (initial := initial)
    (opts := opts) (host := host) (policy := policy)
    (unbranded create) (code firstCode) ((same _ diff).trans firstFree) args
  have again : Code r mid after (.generatorMethod false op) := by
    obtain ⟨_,found,props⟩ := secondCode.2.live
    have ne : after ≠ g := by rintro rfl; rw [unused] at found; contradiction
    have sep : after ≠ id := by rintro rfl; rw [firstFree] at found; contradiction
    exact ⟨_,((retain _ ne sep).trans (same _ ne)).trans found,props⟩
  have fresh := ((retain _ other separate).trans (same _ other)).trans secondFree
  obtain ⟨final,out,second,done,back,result,keep⟩ := stop (initial := initial)
    (opts := opts) (host := host) (policy := policy) paused again fresh b
  exact ⟨_,_,_,_,_,_,firstCode,secondCode,create,step,second,stack,back.trans stack,
    paused,done,seen,(keep id diff separate.symm).trans seen,result⟩

end Ecma262.Runtime.GeneratorAudit
