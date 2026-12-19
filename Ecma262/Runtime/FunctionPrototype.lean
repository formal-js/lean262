module

public import Ecma262.Runtime.FunctionPrototype.Public
public import Ecma262.Runtime.HostLayer.Source

@[expose] public section

namespace Ecma262.Runtime.FunctionPrototype
open HostLayer.Source ReferenceRecords
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {δ : Dispatch} {r initial : Realm} {h f : Heap} {o : ObjectId}
    {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
    {recv : Value} {args : List Value}
local notation "dispatch" => ecmaDispatch initial opts host policy

def text (δ : Dispatch) : Value → Effect Value
  | .object id => fun h f out => ∃ c, h.objects id = some c ∧ Printed δ h id c f out
  | _ => ReferenceRecords.failure .typeError

theorem source : run δ (functionToString recv) = text δ recv := by
  funext h f out
  apply propext
  cases recv with
  | object id =>
    rw [text]
    constructor
    · intro action
      have live : ∃ c, h.objects id = some c := by
        cases action with
        | step cmd _ =>
          obtain ⟨_,seen,_⟩ := EnvironmentRecords.evidence cmd
          exact ⟨_,seen⟩
      obtain ⟨_,found⟩ := live
      exact ⟨_,found,(print_iff found).mp action⟩
    · rintro ⟨_,found,valid⟩
      exact (print_iff found).mpr valid
  | _ => exact primitive _ (by intro id; nofun)

theorem display (ins : Installed r h) (recv : Value) (args : List Value) :
    ∃ fn, Link r h .display fn ∧ ∀ f out,
      Runs dispatch h (publicCall r .display recv args) f out ↔
        ArrayPublic.observe r fn (text dispatch recv) h f out :=
  installed ins .display (fun _ => source)

end Ecma262.Runtime.FunctionPrototype
