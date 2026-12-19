module

public import Ecma262.Runtime.IteratorWindowAudit.Creation
public import Ecma262.Runtime.ObjectLists.Array
public import Ecma262.Runtime.StandardConstructors.Entries

@[expose] public section

namespace Ecma262.Runtime.IteratorWindowAudit
open ReferenceRecords ArgumentAudit
open LazyFn (Yield)
open ObjectGrouping (Drain collect run_collect)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

inductive Kind where
  | chunks
  | windows (partialOk : Bool)

namespace Kind

def encode : Kind → List Value → List Value
  | .chunks => List.reverse
  | .windows _ => id

theorem inverse (k : Kind) (xs : List Value) : k.encode (k.encode xs) = xs := by
  cases k <;> simp [encode]

def add (k : Kind) (n : Nat) (buf : List Value) (v : Value) : List Value :=
  match k with
  | .chunks => buf ++ [v]
  | .windows _ => (if buf.length = n then buf.tail else buf) ++ [v]

def keepShort : Kind → Bool
  | .chunks => true
  | .windows allow => allow

def resume (k : Kind) (it : IteratorRecord) (n : Nat) (buf : List Value) : LazyState :=
  match k with
  | .chunks => .chunks it n
  | .windows allow => .windows it n allow buf

end Kind

variable {δ : Dispatch} {r : Realm} {it : IteratorRecord} {k : Kind}
    {h z : Heap} {n : Nat} {buf : List Value} {v : Value} {out : Outcome Yield}

def emit (r : Realm) (xs : List Value) (next : LazyState) : Effect (List Value ⊕ Yield) :=
  followed (ObjectLists.array r xs) fun o => success (.inr (some (.object o,next)))

def finalStep (r : Realm) (k : Kind) (n : Nat) (buf : List Value) : Effect (List Value ⊕ Yield) :=
  match k with
  | .chunks => if buf.isEmpty then success (.inr none) else emit r buf .lastPartial
  | .windows allow => if allow && !buf.isEmpty && buf.length < n then emit r buf .lastPartial
                      else success (.inr none)

/-- Both methods perform one IteratorStepValue per turn. Internal
accumulation order differs, but separator-free buffers are specified in
source order. Only a full yield retains an iterator to close. -/
def turn (δ : Dispatch) (r : Realm) (it : IteratorRecord) (k : Kind) (n : Nat)
    (raw : List Value) : Effect (List Value ⊕ Yield) :=
  let buf := k.encode raw
  followed (stepValue δ r it) fun
  | none => finalStep r k n buf
  | some x =>
    let more := k.add n buf x
    if more.length = n then emit r more (k.resume it n more)
    else success (.inl (k.encode more))

theorem run_chunks (arrays : TemplateAudit.Arrays δ) :
    run δ (lazyStep r (.chunks it n)) = collect (turn δ r it .chunks n) [] := by
  unfold lazyStep LazyFn.chunks
  apply run_collect
  intro rev
  simp only [turn,Bind.bind,run_bind,run_take,Kind.encode]
  congr 1; funext item
  cases item <;> simp only [finalStep,Kind.add,Kind.resume,List.reverse_cons,
    List.reverse_append,List.reverse_nil,List.nil_append,List.reverse_reverse,List.singleton_append,
    List.isEmpty_reverse,List.length_append,List.length_nil,List.length_cons,List.length_reverse,
    run_if,Bind.bind,run_bind,pure,run_done,LazyFn.yieldList,ObjectLists.run_array arrays,
    followed_assoc,followed_success,emit]

theorem run_windows (arrays : TemplateAudit.Arrays δ) (allow : Bool) :
    run δ (lazyStep r (.windows it n allow buf)) =
      collect (turn δ r it (.windows allow) n) buf := by
  unfold lazyStep LazyFn.windows
  apply run_collect
  intro saved
  simp only [turn,Bind.bind,run_bind,run_take,Kind.encode,id]
  congr 1; funext item
  cases item <;> simp only [finalStep,Kind.add,Kind.resume,
    run_if,Bind.bind,run_bind,pure,run_done,LazyFn.yieldList,ObjectLists.run_array arrays,
    followed_assoc,followed_success,emit] <;> rfl

end Ecma262.Runtime.IteratorWindowAudit
