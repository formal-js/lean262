module

public import Ecma262.Runtime.GeneratorAudit.Terminal
public import Ecma262.Runtime.ArrayFromAsync.Continuation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open Enumeration (ResultMethods publish create_iff)
open SimpleAudit (before extend_suspension split_suspension)
variable {k : Outcome Value → Program Value} {point : SuspensionPoint}

private def Immediate (p : Program α) : Prop :=
  ∀ δ h f point k, ¬ Suspends δ h p f point k

private theorem seq {p : Program α} {k : α → Program β}
    (first : Immediate p) (rest : ∀ v, Immediate (k v)) : Immediate (Program.bind p k) := by
  intro δ h f point resume stop
  rcases split_suspension stop with ⟨_,bad,_⟩|⟨_,_,_,bad⟩
  · exact first _ _ _ _ _ bad
  · exact rest _ _ _ _ _ _ bad

private def direct : {α : Type} → Command α → Prop
  | _,.suspendAt _ | _,.yieldValue _ => False
  | _,_ => True

private theorem issue {cmd : Command α} (yes : direct cmd) : Immediate (.issue cmd) := by
  intro δ h f point k stop
  cases stop with
  | step _ rest => cases rest
  | here | yielded => exact False.elim yes

private theorem make_direct (r : Realm) (v : Value) :
    Immediate (createIterResultObject r v false) := by
  have data (o : ObjectId) (k : Key) (x : Value) : Immediate (createDataPropertyOrThrow o k x) := by
    unfold createDataPropertyOrThrow checkSuccess
    refine seq (issue (by exact True.intro)) ?_
    intro ok
    cases ok <;> intro δ h f point k stop <;> cases stop
  unfold createIterResultObject
  refine seq (p := ordinaryObjectCreate (some r.objectProto)) (issue (by exact True.intro)) ?_
  intro o
  refine seq (data o (key "value") v) ?_
  intro _
  refine seq (data o (key "done") (.boolean false)) ?_
  intro _ δ h f point k stop
  cases stop

private def Spec (h f : Heap) : {α : Type} → Command α → Outcome α → Prop
  | _,.yieldValue _,_ => False
  | _,.generatorKind,out => f = h ∧ out = .ok h.generatorKind
  | _,_,_ => True

private theorem effect {cmd : Command α} {o : Outcome α} (go : Executes δ h cmd f o) :
    Spec h f cmd o := by
  cases go <;> try exact True.intro
  exact ⟨rfl,rfl⟩

/-- A synchronous Yield cannot silently skip suspension. No execution
rule on the issuing stack supplies an immediate yieldValue answer. -/
theorem no_result (ordinary : ResultMethods δ) (sync : h.generatorKind = some false) :
    ¬ Runs δ h (yieldOp r v) f out := by
  intro go
  cases go with
  | step cmd tail =>
    obtain ⟨rfl,rfl⟩ := effect cmd
    dsimp only [Program.bind] at tail
    rw [sync] at tail
    change Runs δ _ (Program.bind (createIterResultObject r v false)
      (fun id => Program.issue (.yieldValue (.object id)))) _ _ at tail
    rcases Conventions.question_iff.mp tail with ⟨_,_,_,next⟩|⟨_,bad,_⟩
    · cases next with
      | step step _ => exact effect step
    · obtain ⟨_,_,_,eq⟩ := (create_iff ordinary).mp bad
      contradiction

/-- The result is created in the executing generator's realm. The
resumption receives *exactly* the supplied completion, with no new
allocation or access to the yielded object's properties. -/
theorem yield_iff (ordinary : ResultMethods δ) (sync : h.generatorKind = some false) :
    Suspends δ h (yieldOp r v) f point k ↔
      ∃ id, h.objects id = none ∧ f = publish r h id v false ∧
        point = .yielding (.object id) ∧ k = Program.endWith := by
  constructor
  · intro stop
    unfold yieldOp at stop
    rcases split_suspension stop with ⟨_,bad,_⟩|⟨_,_,read,rest⟩
    · exact False.elim (issue (by exact True.intro) _ _ _ _ _ bad)
    cases read with
    | step cmd tail =>
      cases tail
      obtain ⟨rfl,kind⟩ := effect cmd
      cases Except.ok.inj kind
      rw [sync] at rest
      change Suspends δ _ (Program.bind (createIterResultObject r v false)
        (fun id => Program.issue (.yieldValue (.object id)))) _ _ _ at rest
      rcases split_suspension rest with ⟨_,bad,_⟩|⟨_,_,make,stop⟩
      · exact False.elim (make_direct _ _ _ _ _ _ _ bad)
      obtain ⟨id,free,rfl,eq⟩ := (create_iff ordinary).mp make
      cases eq
      cases stop with
      | step _ done => cases done
      | yielded => exact ⟨_,free,rfl,rfl,rfl⟩
  · rintro ⟨id,free,rfl,rfl,rfl⟩
    refine .step .generatorKind ?_
    dsimp only [Program.bind]
    rw [sync]
    exact before ((create_iff ordinary).mpr ⟨id,free,rfl,rfl⟩) .yielded

end Ecma262.Runtime.GeneratorAudit
