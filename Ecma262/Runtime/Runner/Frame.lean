module

public import Ecma262.Runtime.Runner.MethodCache
public import Ecma262.Runtime.Context
public import Ecma262.Runtime.Errors

@[expose] public section

namespace Ecma262.Runtime.Runner

/-- A decomposition of the actual dispatched program. The index rules
out certifying a different body. A call may run preparation and cleanup
in the caller, with an arbitrary callee between them. -/
inductive Frame : {α : Type} → Program α → Type 1 where
  | localRun (p : Program α) : Frame p
  | enter (ctx : ExecutionContext) (p : Program α) : Frame (withContext ctx p)
  | bind {p : Program β} {k : β → Program α} (first : Frame p) (next : ∀ x, Frame (k x)) :
      Frame (Program.bind p k)
  | capture (first : Frame p) : Frame (Program.capture p)

def Frame.expose (r : Realm) {p : Program α} (f : Frame p) : Frame (exposeThrow r p) :=
  .bind (.capture f) (fun _ => .localRun _)

structure Certified (request : Option (Program α)) where
  body : Program α
  defined : request = some body
  frame : Frame body

structure Frames (δ : Dispatch) where
  method : {α : Type} → (stack : ContextStack) → (o : ObjectId) → (c : Cell) → (m : Method α) →
    Option (Certified (δ.body stack o c m))
  eval : (r : Realm) → (v : Value) → (strict : Bool) → Option (Certified (δ.eval r v strict))
  resolve : MethodCache.Resolve δ := MethodCache.ordinary δ

def noFrames (δ : Dispatch) : Frames δ where
  method _ _ _ _ := none
  eval _ _ _ := none

end Ecma262.Runtime.Runner
