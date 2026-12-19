module

public import Ecma262.Runtime.Runner.PropertyIndex
public import Ecma262.Runtime.FunctionExecution

@[expose] public section

namespace Ecma262.Runtime.Runner.MethodCache

/-- Only translation is shared. Each invocation still runs the entire
call program in the current heap, with its own receiver and arguments. -/
def compile (c : Cell) : Option FunctionCode := do
  let .function slots := c.flavor | none
  let some r := c.realm | none
  (compileFunction r slots {}).toOption

structure Entry where
  cell : Cell
  code : Thunk (Option FunctionCode)
  valid : code.get = compile cell
  writes : Nat

def enter (c : Cell) : Entry := ⟨c,Thunk.mk fun _ => compile c,rfl,0⟩

/-- Periodically rebuild the property lookup for an identity that is
written many times. This also starts a fresh translation thunk. -/
def update (c : Cell) (previous : Option Entry) : Entry :=
  let n := (previous.map Entry.writes).getD 0 + 1
  {enter c with writes := n}

def indexedUpdate (c : Cell) (previous : Option Entry) : Entry :=
  let n := (previous.map Entry.writes).getD 0 + 1
  {enter (PropertyIndex.pack c n) with writes := n}

@[csimp] theorem update_eq : @update = @indexedUpdate := by
  funext c previous
  simp only [update,indexedUpdate,PropertyIndex.pack_eq]

abbrev Resolve (δ : Dispatch) :=
  {α : Type} → (stack : ContextStack) → (o : ObjectId) → (v : Entry) → (m : Method α) →
    {p : Option (Program α) // p = δ.body stack o v.cell m}

def ordinary (δ : Dispatch) : Resolve δ :=
  fun {_} stack o v m => ⟨δ.body stack o v.cell m,rfl⟩

def resolve (initial : Realm) (host : Host) (policy : Option Sort.Policy) :
    Resolve (ecmaDispatch initial {} host policy)
  | _, stack, o, v, .call recv args =>
    match flavor : v.cell.flavor, owner : v.cell.realm with
    | .function slots, some r =>
      ⟨v.code.get.map (fun code => ordinaryCall r o slots code recv args),by
        simp only [v.valid,compile,flavor,owner,ecmaDispatch,functionBody]
        cases (compileFunction r slots {}).toOption <;> rfl⟩
    | _, _ => ordinary _ stack o v (.call recv args)
  | _, stack, o, v, .construct args target =>
    match flavor : v.cell.flavor, owner : v.cell.realm with
    | .function slots, some r =>
      let caller := (stack.head?.map ExecutionContext.realm).getD initial
      ⟨if v.cell.constructor then
        v.code.get.map (fun code => ordinaryConstruct caller r o slots v.cell.constructorKind code args target)
       else none,by
        simp only [v.valid,compile,flavor,owner,ecmaDispatch,functionBody]
        cases (compileFunction r slots {}).toOption <;> cases v.cell.constructor <;> rfl⟩
    | _, _ => ordinary _ stack o v (.construct args target)
  | _, stack, o, v, m => ordinary _ stack o v m

end Ecma262.Runtime.Runner.MethodCache
