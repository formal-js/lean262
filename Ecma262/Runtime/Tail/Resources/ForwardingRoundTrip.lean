module

public import Ecma262.Runtime.Tail.Resources.ForwardingEcho

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.Forwarding
open Effects (Target)
open GeneratorAudit (echo parked exhausted terminalResult link installedFrame)
open Enumeration (hasDone)
open PromiseAudit (Code)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {start r home : Realm} {opts : ScriptSyntax.Options} {host : Host}
  {policy : Option Sort.Policy} {h f : Heap} {ctx : ExecutionContext} {p q : List Site}
  {g fn id last : ObjectId} {a : Site} {op : GeneratorMethod}
local notation "machine" => ecmaDispatch start opts host policy

def Kept (h f : Heap) := ∀ ⦃o c⦄, h.objects o = some c → f.objects o = some c

theorem Kept.code {tag : Builtin} (keep : Kept h f) (old : Code r h fn tag) :
    Code r f fn tag := by
  obtain ⟨c,live,rest⟩ := old.live
  exact ⟨c,keep live,rest⟩

theorem Kept.linked (keep : Kept h f) (old : ∀ a ∈ p, a.live h) :
    ∀ a ∈ p, a.live f := by
  intro b mem
  obtain ⟨c,live,rest⟩ := (old b mem).live
  exact ⟨c,keep live,rest⟩

structure Public (a : Site) (h : Heap) : Prop where
  installed : FunctionPrototype.Installed a.realm h
  method : FunctionPrototype.Link a.realm h .call a.fn

theorem Public.retained (source : Public a h) (keep : Kept h f) : Public a f := by
  obtain ⟨c,live,fields⟩ := source.installed.prototype
  have same : f.objects a.realm.functionProto = h.objects a.realm.functionProto :=
    (keep live).trans live.symm
  have lift {op fn} (known : FunctionPrototype.Link a.realm h op fn) :
      FunctionPrototype.Link a.realm f op fn := by
    obtain ⟨u,seen,parts⟩ := known.2.live
    refine ⟨?_,u,keep seen,parts⟩
    simp only [StandardObjects.own,same]
    exact known.1
  refine ⟨⟨⟨c,keep live,fields⟩,?_,?_⟩,lift source.method⟩
  · simp only [StandardObjects.own,same]
    exact source.installed.constructor
  · intro op
    obtain ⟨o,link⟩ := source.installed.methods op
    exact ⟨o,lift link⟩

def publicCall (a : Site) (more : List Site) (x : Target) :=
  let y := around x more
  FunctionPrototype.publicCall a.realm .call (.object y.fn) (y.recv :: y.args)

theorem Public.runs {x : Target} {out : Outcome Value} (source : Public a h)
    (route : Routed machine h (a :: p) x f out) : Runs machine h (publicCall a p x) f out :=
  (route.toAgrees.public source.installed source.method).mpr route.bounded

/-- The two invocations may use completely different forwarding chains.
Generator creation is real, the first call stores the residual closure,
and the second enters it with the requested normal, return or throw input.
The borrowed methods and the generator body can originate in different realms. -/
theorem journey (layout : GeneratorFunctions.Family r h false)
    (one : ∀ a ∈ p, a.live h) (two : ∀ a ∈ q, a.live h)
    (top : h.contexts.head? = some ctx) (unused : h.objects g = none)
    (vacant : h.generators g = none) (firstFree : h.objects id = none)
    (secondFree : h.objects last = none)
    (diff : id ≠ g) (other : last ≠ g) (separate : last ≠ id)
    (op : GeneratorMethod) (args : List Value) (x y : Value) (proto : ObjectId) :
    ∃ next after made mid final out,
      link r h .next next ∧ link r h op after ∧
      Runs machine h (createIteratorFromClosure (echo ctx.realm x) none proto) made (.ok g) ∧
      Kept h made ∧ Kept h mid ∧
      Routed machine made p (method next g args) mid (.ok (.object id)) ∧
      Routed machine mid q (method after g [y]) final out ∧
      mid.contexts = h.contexts ∧ final.contexts = h.contexts ∧
      parked mid g proto ctx.realm ∧ exhausted final g proto ∧
      mid.objects id = some (hasDone ctx.realm x false) ∧
      final.objects id = some (hasDone ctx.realm x false) ∧ terminalResult r op y last final out := by
  obtain ⟨next,find⟩ := GeneratorAudit.lookup layout .next
  obtain ⟨after,later⟩ := GeneratorAudit.lookup layout op
  let made := installedFrame h g proto none {base := .create none} ctx (echo ctx.realm x)
  have make : Runs machine h (createIteratorFromClosure (echo ctx.realm x) none proto)
      made (.ok g) := (GeneratorAudit.creation ..).mpr ⟨ctx,g,top,unused,vacant,rfl,rfl⟩
  have same (i : ObjectId) (ne : i ≠ g) : made.objects i = h.objects i := Heap.get_other _ _ _ _ ne
  have early : Kept h made := by
    intro o c live
    have ne : o ≠ g := by rintro rfl; rw [unused] at live; contradiction
    exact (same _ ne).trans live
  have empty := GeneratorAudit.unbranded make
  have methodOne := early.code find.2
  obtain ⟨mid,go,paused,stack,seen,retain⟩ := GeneratorAudit.start (initial := start)
    (opts := opts) (host := host) (policy := policy) empty methodOne ((same _ diff).trans firstFree) args
  have pass : Kept h mid := by
    intro o c live
    have ne : o ≠ g := by rintro rfl; rw [unused] at live; contradiction
    have sep : o ≠ id := by rintro rfl; rw [firstFree] at live; contradiction
    exact (retain o ne sep).trans (early live)
  have methodTwo := pass.code later.2
  have free := ((retain _ other separate).trans (same _ other)).trans secondFree
  obtain ⟨final,out,done,closed,back,result,kept⟩ := GeneratorAudit.stop (initial := start)
    (opts := opts) (host := host) (policy := policy) paused methodTwo free y
  exact ⟨next,after,made,mid,final,out,find,later,make,early,pass,
    (first (early.linked one) methodOne empty args).route go,
    (second (pass.linked two) methodTwo paused y).route done,
    stack,back.trans stack,paused,closed,seen,(kept id diff separate.symm).trans seen,result⟩

end Ecma262.Runtime.Tail.Resources.Forwarding
