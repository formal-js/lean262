module

public import Ecma262.Runtime.Runner.Modules

@[expose] public section

namespace Ecma262.Runtime.ModuleExamples

open Runner.Modules

def a : ModuleId := ⟨0⟩
def b : ModuleId := ⟨1⟩
def c : ModuleId := ⟨2⟩
def d : ModuleId := ⟨3⟩
def e : ModuleId := ⟨4⟩

inductive Graph where
  | chain | cycle | asynchronous
  deriving DecidableEq, Repr

/-- Ordered requests of the four figures. The missing-module example
is kept separate since its only edge cannot have a Module Record. -/
def Graph.edges : Graph → List (List ModuleId)
  | .chain => [[b],[c],[]]
  | .cycle => [[b,c],[a],[]]
  | .asynchronous => [[b,c],[d],[d,e],[a],[]]

def Graph.indices : Graph → List Nat
  | .chain => [0,1,2]
  | .cycle => [0,0,2]
  | .asynchronous => [0,0,0,0,4]

inductive Example where
  | chain | badImport | throwB | missing
  | cycle | badCycleImport | throwA
  | asynchronous | rejectC
  deriving DecidableEq, Repr

def Example.graph : Example → Option Graph
  | .chain | .badImport | .throwB => some .chain
  | .cycle | .badCycleImport | .throwA => some .cycle
  | .asynchronous | .rejectC => some .asynchronous
  | .missing => none

def Example.linkError : Example → Bool
  | .badImport | .badCycleImport => true
  | _ => false

/-- Give D and B two actual awaits apiece, and E and C only one.
FIFO Promise jobs then realize the completion order E, D, C, B, A.
The failure branch throws the same distinguished JS value, null. -/
def Example.units (exampleId : Example) : List UnitSource :=
  match exampleId with
  | .missing => [⟨lit "A",lit "import 'missing';",false⟩]
  | .chain | .badImport | .throwB =>
    [⟨lit "A",lit "import 'B';",false⟩,
     ⟨lit "B",match exampleId with
       | .badImport => lit "import {x} from 'C';"
       | .throwB => lit "import 'C';throw null;"
       | _ => lit "import 'C';",false⟩,
     ⟨lit "C",lit "",false⟩]
  | .cycle | .badCycleImport | .throwA =>
    [⟨lit "A",match exampleId with
       | .badCycleImport => lit "import 'B';import {x} from 'C';"
       | .throwA => lit "import 'B';import 'C';throw null;"
       | _ => lit "import 'B';import 'C';",false⟩,
     ⟨lit "B",lit "import 'A';",false⟩,
     ⟨lit "C",lit "",false⟩]
  | .asynchronous | .rejectC =>
    [⟨lit "A",lit "import 'B';import 'C';await 0;",false⟩,
     ⟨lit "B",lit "import 'D';await 0;await 0;",false⟩,
     ⟨lit "C",if exampleId = .rejectC then lit "import 'D';import 'E';await 0;throw null;"
       else lit "import 'D';import 'E';await 0;",false⟩,
     ⟨lit "D",lit "import 'A';await 0;await 0;",false⟩,
     ⟨lit "E",lit "await 0;",false⟩]

/-- All fields in the draft tables, plus the cycle root. The distinction
between an absent evaluation error and an exception containing null is
essential here. -/
structure Row where
  ancestor : Option Nat
  status : ModuleStatus
  order : AsyncOrder := .unset
  parents : List ModuleId := []
  pending : Option Nat := none
  error : Option Value := none
  root : Option ModuleId := none
  deriving DecidableEq

def row (x : ModuleRecord) : Row :=
  ⟨x.dfsAncestorIndex,x.status,x.asyncEvaluationOrder,x.asyncParentModules,
    x.pendingAsyncDependencies,x.evaluationError,x.cycleRoot⟩

def records (h : Heap) (n : Nat) : Option (List ModuleRecord) :=
  (List.range n).mapM fun i => h.modules ⟨i⟩

def rows (h : Heap) (n : Nat) := (records h n).map (List.map row)

def edges (h : Heap) (n : Nat) : Option (List (List ModuleId)) := do
  let ms ← records h n
  ms.mapM fun x => x.requests.mapM (getImportedModule x.loaded)

def initial (n : Nat) (status : ModuleStatus) : List Row :=
  List.replicate n {ancestor := none,status}

def Graph.afterLink (g : Graph) (fails : Bool) : List Row :=
  g.indices.zipIdx.map fun (low,i) =>
    {ancestor := some low,status := if fails && i < 2 then .unlinked else .linked}

inductive Settlement where
  | pending | fulfilled (value : Value) | rejected (value : Value)
  deriving DecidableEq

def settlement (h : Heap) (p : ObjectId) : Option Settlement := do
  match (← (← h.objects p).promise).state with
  | .pending .. => return .pending
  | .fulfilled v => return .fulfilled v
  | .rejected v => return .rejected v

structure Snapshot where
  fields : List Row
  state : Settlement := .pending
  deriving DecidableEq

def snapshot (h : Heap) (n : Nat) (p : ObjectId) : Option Snapshot := do
  let cap ← (← h.modules a).topLevelCapability
  guard (cap.promise = p)
  return ⟨← rows h n,← settlement h p⟩

def syncEnd (cycle fails : Bool) : Snapshot :=
  let error := if fails then some Value.null else none
  let mk (low : Nat) (root : Option ModuleId) (err : Option Value) : Row :=
    {ancestor := some low,status := .evaluated,pending := some 0,error := err,root}
  ⟨[mk 0 (if fails then none else some a) error,
    mk (if cycle then 0 else 1) (if fails then none else some (if cycle then a else b)) error,
    mk 2 (some c) none],if fails then .rejected .null else .fulfilled .undefined⟩

namespace Async

def waiting (order : Nat) (parents : List ModuleId) (pending : Nat)
    (root : ModuleId := a) (index : Nat := 0) : Row :=
  ⟨some index,.evaluatingAsync,.order order,parents,some pending,none,some root⟩

def finished (x : Row) (error : Option Value := none) : Row :=
  {x with status := .evaluated,order := .done,error}

def startA := waiting 4 [] 2
def startB := waiting 1 [a] 1
def startC := waiting 3 [a] 2
def startD := waiting 0 [b,c] 0
def startE := waiting 2 [c] 0 e 4
def readyB := waiting 1 [a] 0
def readyC := waiting 3 [a] 0
def readyA := waiting 4 [] 0

def launched : Snapshot := ⟨[startA,startB,startC,startD,startE],.pending⟩
def afterE : Snapshot :=
  ⟨[startA,startB,waiting 3 [a] 1,startD,finished startE],.pending⟩
def afterD : Snapshot :=
  ⟨[startA,readyB,readyC,finished startD,finished startE],.pending⟩
def afterC : Snapshot :=
  ⟨[waiting 4 [] 1,readyB,finished readyC,finished startD,finished startE],.pending⟩
def afterB : Snapshot :=
  ⟨[readyA,finished readyB,finished readyC,finished startD,finished startE],.pending⟩
def afterA : Snapshot :=
  ⟨[finished readyA,finished readyB,finished readyC,finished startD,finished startE],
    .fulfilled .undefined⟩

/-- The normative rejection algorithm retains A's pending count.
GatherAvailableAncestors subsequently skips the errored cycle root. -/
def rejected (bFinished : Bool) : Snapshot :=
  ⟨[finished startA (some .null), if bFinished then finished readyB else readyB,
    finished readyC (some .null),finished startD,finished startE],.rejected .null⟩
end Async

def Example.stages : Example → List Snapshot
  | .chain => [syncEnd false false]
  | .throwB => [syncEnd false true]
  | .cycle => [syncEnd true false]
  | .throwA => [syncEnd true true]
  | .asynchronous =>
    [Async.launched,Async.afterE,Async.afterD,Async.afterC,Async.afterB,Async.afterA]
  | .rejectC => [Async.launched,Async.afterE,Async.afterD,Async.rejected false,Async.rejected true]
  | _ => []

end Ecma262.Runtime.ModuleExamples
