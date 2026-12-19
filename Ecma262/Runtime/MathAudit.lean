module

public import Ecma262.Runtime.MathAudit.Choice
public import Ecma262.Runtime.MathAudit.Random

@[expose] public section

namespace Ecma262.Runtime.MathAudit

open RealmStages
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {initial r s : Realm} {h final : Heap} {opts : ScriptSyntax.Options}
  {policy : Option Sort.Policy} {host : Host}
  {args : List Value} {recv : Value} {out : Outcome Value}
  {source : Math.RandomStreams Nat}

local notation "dispatch" => ecmaDispatch initial opts host policy

theorem Installed.not_callable (ok : Installed r h) :
    Runs dispatch h (call (.object r.mathObject) recv args) final out ↔
    final = h ∧ out = .error (.fault .typeError) := by
  obtain ⟨c,target,_⟩ := ok.object
  change Runs _ _ (Program.bind (read r.mathObject) (fun c =>
    if c.callable then invoke r.mathObject (.call recv args) else .raise .typeError)) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at target.found,target.notCall,ite_eq_right (by decide)]
  exact EnvironmentRecords.finish_iff

theorem Installed.not_constructor (ok : Installed r h) :
    Runs dispatch h (isConstructor (.object r.mathObject)) final outBool ↔
    final = h ∧ outBool = .ok false := by
  obtain ⟨c,target,_⟩ := ok.object
  change Runs _ _ (Program.bind (read r.mathObject) (fun c => .done c.constructor)) _ _ ↔ _
  rw [CollectionKeys.Methods.read_at target.found,target.notCtor]
  exact EnvironmentRecords.finish_iff

/-- All methods other than random, including the iterable-consuming
sumPrecise. A method fetched in one realm can be called in another, and
the receiver is unrestricted. -/
theorem Installed.api (ok : Installed r h) (op : MathMethod) :
    ∃ fn, StringInstances.Query dispatch h (get r.mathObject (.str (name op))) (.object fn) ∧
      Linked r h op fn ∧
      ∀ recv args final out, Runs dispatch h
        (Program.bind (get r.mathObject (.str (name op))) (fun f => call f recv args)) final out ↔
        Public r fn (action dispatch r args op) h final out := by
  obtain ⟨fn,found,link⟩ := ok.select (initial := initial) (opts := opts) (host := host)
    (policy := policy) op
  exact ⟨fn,found,link,fun _ _ _ _ => found.bind_iff.trans link.public_iff⟩

theorem Installed.random_iff (ok : Installed r h) :
    Runs dispatch h
      (Program.bind (get r.mathObject (key "random")) (fun f => call f recv args)) final out ↔
    ∃ src, host.random = some src ∧ final = sampled h r.identity ∧
      out = .ok (.number (src.stream r.identity (h.randomCounts r.identity))) := by
  obtain ⟨fn,found,link⟩ := ok.select_random (initial := initial) (opts := opts) (host := host)
    (policy := policy)
  exact found.bind_iff.trans link.call_iff

/-- The two Math instances can be installed consecutively in the very
same heap. The second installation preserves every method of the first.
A finite sequence of public calls witnesses the required distinction. -/
theorem two_realms (different : r.identity ≠ s.identity) (objects : s.mathObject ≠ r.mathObject)
    (zeroR : h.randomCounts r.identity = 0) (zeroS : h.randomCounts s.identity = 0)
    (vacantR : h.objects r.mathObject = none) (vacantS : h.objects s.mathObject = none)
    (boundR : r.mathObject.id < next) (boundS : s.mathObject.id < next)
    (free : Clear ⟨h,next⟩) (available : host.random = some source) :
    ∃ first g a b, Runs (stageDispatch r) h (installMath r) first (.ok ()) ∧
      Runs (stageDispatch s) first (installMath s) g (.ok ()) ∧
      Installed r g ∧ Installed s g ∧
      Runs dispatch g (get r.mathObject (key "random")) g (.ok (.object a)) ∧
      Runs dispatch g (get s.mathObject (key "random")) g (.ok (.object b)) ∧
      a ≠ b ∧ ∃ n m last xs ys,
        Calls dispatch a g (List.replicate n (.undefined,[])) m xs ∧
        Calls dispatch b m (List.replicate n (.undefined,[])) last ys ∧ xs ≠ ys := by
  obtain ⟨first,buildR,installed,countsR,_,kept,k,le,clear⟩ := install r h next vacantR boundR free
  obtain ⟨g,buildS,second,countsS,same,_⟩ := install s first k
    ((kept _ boundS objects).trans vacantS) (Nat.lt_of_lt_of_le boundS le) clear
  have original := installed.kept same
  obtain ⟨a,gotA,linkA⟩ := original.random (initial := initial) (opts := opts)
    (host := host) (policy := policy)
  obtain ⟨b,gotB,linkB⟩ := second.random (initial := initial) (opts := opts)
    (host := host) (policy := policy)
  refine ⟨first,g,a,b,buildR,buildS,original,second,gotA,gotB,?_,
    linkA.different linkB different ?_ ?_ available⟩
  · rintro rfl
    obtain ⟨c,u,cr,_⟩ := linkA.live
    obtain ⟨d,v,ds,_⟩ := linkB.live
    cases Option.some.inj (u.symm.trans v)
    exact different (congrArg Realm.identity (Option.some.inj (cr.symm.trans ds)))
  · rw [countsS,countsR,zeroR]
  · rw [countsS,countsR,zeroS]

end Ecma262.Runtime.MathAudit
