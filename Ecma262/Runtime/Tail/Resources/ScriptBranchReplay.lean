module

public import Ecma262.Runtime.Tail.Resources.ScriptBranch

@[expose] public section

namespace Ecma262.Runtime.Tail.Resources.ScriptBranch
open Grammar
open Branch (count Compiled ready invokeAt body)
open InvariantAudit.Callable (context)
open Lexical (atStack Room short)
open Effects (released)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Realm} {s : FunctionSlots} {fn : ObjectId} {h f : Heap}
  {i m n k : Nat} {host : Host} {policy : Option Sort.Policy}
  {src : Source} {tree : Node} {t : OrdinaryFunctionSyntax}
local notation "machine" => ecmaDispatch r {} host policy

/-- The ordinary semantics keeps precisely this much of each tail caller:
the realm, function and script identity. The compact interpreter keeps the
same current frame plus the nearest predecessor with an origin. -/
def logical (r : Realm) (s : FunctionSlots) (fn : ObjectId) : ExecutionContext :=
  {realm := r,function := some fn,origin := s.origin}

def history (r : Realm) (s : FunctionSlots) (fn : ObjectId) (xs : ContextStack) (j : Nat) :=
  List.replicate j (logical r s fn) ++ xs

theorem history_next (r : Realm) (s : FunctionSlots) (fn : ObjectId) (xs : ContextStack) (j : Nat) :
    history r s fn xs (j+1) = history r s fn (logical r s fn :: xs) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (List.cons (logical r s fn)) ih

def ordinary (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId) (k n : Nat) (xs : ContextStack) :=
  ready (atStack h xs) r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ (count n)

/-- In addition to an ordinary invocation with the original logical call
history, we witness its argument instantiation, the entire non-stack heap,
and the exact compact stack at the start of the body. -/
structure Replay (δ : Dispatch) (h : Heap) (r : Realm) (s : FunctionSlots) (fn : ObjectId)
    (k n : Nat) (xs : ContextStack) (f : Heap) : Prop where
  invoke : Runs δ (atStack h xs) (invokeAt fn n) (atStack f xs) (.ok (count 0))
  bind : Runs δ (CallableAudit.frame (atStack h xs) r fn s ⟨k⟩)
    (functionDeclarationInstantiation r fn s (Branch.code (body r)) [count n])
    (ordinary h r s fn k n xs) (.ok ())
  compactBind : Runs δ (CallableAudit.frame (short h) r fn s ⟨k⟩)
    (functionDeclarationInstantiation r fn s (Branch.code (body r)) [count n])
    (point h r s fn k n) (.ok ())
  heap : atStack (point h r s fn k n) (ordinary h r s fn k n xs).contexts =
    ordinary h r s fn k n xs
  compressedBody : compressed (ordinary h r s fn k n xs).contexts = (point h r s fn k n).contexts
  agreement : Agreement (ordinary h r s fn k n xs).contexts (point h r s fn k n).contexts
  full : (ordinary h r s fn k n xs).contexts = context r fn s ⟨k⟩ :: xs
  transfer : n ≠ 0 → Runs δ (ordinary h r s fn k n xs) prepareForTailCall
    (atStack (point h r s fn k n) (logical r s fn :: xs)) (.ok ())

theorem Path.ordinary (p : Path machine r s fn i m h k n f) (cert : Compiled {} r s)
    (xs : ContextStack) (same : inheritedFrame xs = inheritedFrame h.contexts) :
    Replay machine h r s fn k n xs f := by
  have space : Room h k := by cases p <;> assumption
  have shorter := (Branch.space space).stack (inheritedFrame h.contexts)
  have long := (Branch.space space).stack xs
  have equal : compressed (ScriptBranch.ordinary h r s fn k n xs).contexts =
      (point h r s fn k n).contexts :=
    congrArg (List.cons (context r fn s ⟨k⟩)) same
  have saved := Branch.stage_agrees h r fn s ⟨k⟩ ⟨k⟩ ⟨k+1⟩ n xs
  refine ⟨p.replay cert xs,Branch.setup cert.shape (p.start.stack xs).intrinsic long _,
    Branch.setup cert.shape (p.start.stack _).intrinsic shorter _,saved _,equal,?_,rfl,?_⟩
  · rw [←equal]
    exact (compressed_spec _).2.2
  · intro _
    exact Effects.release_iff.mpr ⟨saved _,rfl⟩

theorem Path.compare (p : Path machine r s fn i m h k n f) (cert : Compiled {} r s)
    (xs : ContextStack) (same : inheritedFrame xs = inheritedFrame h.contexts)
    (top : AtScript h i) (j : Nat) (bound : j ≤ n) :
    ∃ a, Path machine r s fn i m a (k+2*j) (n-j) f ∧
      Activation machine a r s fn (k+2*j) (n-j) i ∧
      Replay machine a r s fn (k+2*j) (n-j) (history r s fn xs j) f := by
  induction p generalizing j xs with
  | stop link room step =>
    obtain rfl := Nat.eq_zero_of_le_zero bound
    have base := Path.stop link room step
    exact ⟨_,base,activation link room top _,base.ordinary cert xs same⟩
  | @go h f k n link room step rest ih =>
    cases j with
    | zero =>
      have base := Path.go link room step rest
      exact ⟨_,base,activation link room top _,base.ordinary cert xs same⟩
    | succ j =>
      rw [show k+2*(j+1) = k+2+2*j by omega,Nat.succ_sub_succ_eq_sub,history_next]
      apply ih (logical r s fn :: xs) _ (next_header link _ _) j (by omega)
      change inheritedFrame (logical r s fn :: xs) =
        inheritedFrame (logical r s fn :: inheritedFrame h.contexts)
      simp only [inheritedFrame,logical,link.origin,Option.isSome_some,ite_true]

theorem Execution.comparison (ex : Execution machine r src tree t h i k n f)
    (one : h.contexts.length = 1) (j : Nat) (bound : j ≤ n) :
    let closure := state h r tree i n t
    let frames := history r closure ⟨k⟩ (scriptContext r i :: h.contexts) j
    ∃ a, Path machine r closure ⟨k⟩ i n a (k+1+2*j) (n-j) f ∧
      Activation machine a r closure ⟨k⟩ (k+1+2*j) (n-j) i ∧
      Replay machine a r closure ⟨k⟩ (k+1+2*j) (n-j) frames f ∧
      (ordinary a r closure ⟨k⟩ (k+1+2*j) (n-j) frames).contexts.length = j+3 := by
  intro closure frames
  have top : AtScript (root h r tree i n t k) i := ⟨scriptContext r i,h.contexts,rfl,rfl⟩
  obtain ⟨a,path,act,replay⟩ := ex.path.compare (ex.source.call i _)
    (scriptContext r i :: h.contexts) rfl top j bound
  refine ⟨a,path,act,replay,?_⟩
  change (context r ⟨k⟩ closure ⟨k+1+2*j⟩ :: frames).length = j+3
  simp only [frames,history,List.length_cons,List.length_append,List.length_replicate,one]

end Ecma262.Runtime.Tail.Resources.ScriptBranch
