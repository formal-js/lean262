module

public import Ecma262.Runtime.PromiseAudit
public import Ecma262.Runtime.ProxyAudit.Reentrant
public import Ecma262.Runtime.ArrayJoin.Effects

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.PromiseHandlers
open ReferenceRecords PromiseAudit StandardObjects
open TemplateAudit (Exact)
open ProxyAudit (exact_bind)

set_option maxRecDepth 8192
set_option maxHeartbeats 2700000

variable {r caller : Realm} {h f : Heap} {opts : ScriptSyntax.Options}
    {host : Host} {policy : Option Sort.Policy} {δ : Dispatch}
local notation "dispatch" => ecmaDispatch caller opts host policy

def make (r : Realm) (op : PromiseClosure) (n : Nat) : Effect ObjectId :=
  fun h f out => ∃ o, h.objects o = none ∧ f = close h r o op n ∧ out = .ok o

private theorem define {o : ObjectId} {c : Cell} {k : Key} {d : Descriptor} {b : Ordinary}
    (found : h.objects o = some c)
    (row : δ.body h.contexts o c (.defineOwn k d) = some (saveChange o c (true,b))) :
    Exact δ h (definePropertyOrThrow o k d) (h.set o {c with base := b}) () := by
  have exact : Exact δ h (invoke o (.defineOwn k d)) (h.set o {c with base := b}) true := by
    intro last result
    rw [StringInstances.invoke_iff found row]
    exact ArrayInstances.save_iff found _
  intro last result
  simp only [definePropertyOrThrow,checkSuccess,Bind.bind,exact_bind exact]
  exact ArrayInstances.done_iff

/-- Inversion of the real allocation and metadata writes. The only
choice is the fresh identity. There are no abrupt branches here. -/
theorem run_make (r : Realm) (op : PromiseClosure) (n : Nat) :
    run dispatch (createPromiseClosure r op n) = make r op n := by
  funext h f out
  apply propext
  constructor
  · intro ran
    let c := builtinCell r (.promiseClosure op) (some r.functionProto)
    let lengthCell := {c with base := c.base.put lengthKey (metadata (.number (.ofInt n)))}
    let named := {lengthCell with initialName := some JSString.empty}
    change Runs _ _ (Program.bind (alloc c) (fun o => do
      setFunctionLength o (Number.ofInt n)
      setFunctionName o (.inl (.str JSString.empty))
      return o)) _ _ at ran
    obtain ⟨_,_,allocation,tail⟩ := Conventions.steps_iff.mp ran
    obtain ⟨o,free,rfl,rfl⟩ := ArrayInstances.alloc_iff.mp allocation
    let h₁ := h.set o c
    let h₂ := h₁.set o lengthCell
    let h₃ := h₂.set o named
    have len : Exact dispatch h₁ (setFunctionLength o (Number.ofInt n)) h₂ () :=
      define (c := c) (b := lengthCell.base) (h.get_set ..) rfl
    have mark : Exact dispatch h₂ (write o named) h₃ () :=
      ProxyAudit.write_exact (h₁.get_set o lengthCell) named
    have name : Exact dispatch h₂ (setFunctionName o (.inl (.str JSString.empty)))
        (close h r o op n) () := by
      intro last result
      change Runs _ _ (Program.bind (read o) _) _ _ ↔ _
      rw [CollectionKeys.Methods.read_at (h₁.get_set o lengthCell)]
      change Runs _ _ (Program.bind (write o named) _) _ _ ↔ _
      rw [exact_bind mark]
      exact define (c := named) (b := (closure r op n).base) (h₂.get_set ..) rfl _ _
    change Runs _ _ (Program.bind (setFunctionLength o (Number.ofInt n)) _) _ _ at tail
    rw [exact_bind len] at tail
    change Runs _ _ (Program.bind (setFunctionName o (.inl (.str JSString.empty))) _) _ _ at tail
    rw [exact_bind name] at tail
    exact ⟨o,free,ArrayInstances.done_iff.mp tail⟩
  · rintro ⟨o,free,rfl,rfl⟩
    exact create_closure _ _ _ free

end Ecma262.Runtime.PromiseHandlers
