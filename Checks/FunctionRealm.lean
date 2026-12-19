import Ecma262.Runtime.FunctionRealm
import Ecma262.Runtime.FunctionBind.Exotic

namespace Checks.FunctionRealm
open Ecma262 Runtime Runtime.FunctionRealm

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def function (owner : Realm) : Cell :=
  {base := Ordinary.create (some owner.functionProto),realm := some owner,
    callable := true,flavor := .builtin .booleanValue}

def bound := FunctionBind.fresh none false ⟨0⟩ .undefined []
def handler : Cell := {base := Ordinary.create none}

def start (owner : Realm) : Heap :=
  ((({objects := fun _ => none,envs := fun _ => none} : Heap).set ⟨0⟩ (function owner)).set ⟨1⟩ bound).set ⟨2⟩ handler

theorem cross_realm (owner current : Realm) (data : Option Nat) :
    let h := start owner
    let recd := record ⟨3⟩ data
    ∃ f, Runs (ecmaDispatch current) h
      (twice current .null .undefined ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩ data) f (.ok ()) ∧
      (f.objects ⟨3⟩).any Cell.callable = true ∧
      f.promiseJobs = [⟨.reaction recd .null,some owner,none⟩,
         ⟨.reaction recd .undefined,some current,none⟩] := by
  intro h recd
  have vacant : ProxyAudit.Fresh h ⟨3⟩ ⟨4⟩ ⟨5⟩ :=
    ⟨rfl,rfl,rfl,by decide,by decide,by decide⟩
  exact ⟨_,posts_across_revocation (r := current) (owner := owner)
    (c := bound) (fn := function owner) (t := ⟨1⟩) (target := ⟨0⟩)
    (recv := .undefined) (args := []) rfl rfl rfl rfl rfl rfl vacant ⟨2⟩ .null .undefined data⟩

theorem closed_chain (δ : Dispatch) (r : Realm) (h f : Heap) (o : ObjectId) (out : Outcome Realm) :
    let c := FunctionBind.fresh none false o .null []
    ¬Runs δ (h.set o c) (getFunctionRealm r o) f out := by
  intro c run
  refine Lookup.no_loop (S := (· = o)) rfl ?_ (lookup_iff.mp run).2
  intro i eq cell live
  subst i
  rw [Heap.get_set] at live
  cases live
  exact ⟨o,rfl,rfl⟩

end Checks.FunctionRealm
