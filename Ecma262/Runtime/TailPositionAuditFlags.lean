module

public import Ecma262.Runtime.Tail.Rules
public import Ecma262.Runtime.LoopAudit.Compiler

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.TailPositionAudit
open Grammar StrictMode Tail ScriptSyntax LoopAudit

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {x y root : Node} {i : Nat} {xs : List Node} {nt : NT} {ts : Stream} {ρ : Env}
    {path : List Nat} {origin : StrictOrigin}

/-- State at a source occurrence before compiling that node. The tail
argument already includes the function's strictness. The pending bit carries
a directive through the supplemental async-arrow head. -/
structure Cursor where
  inherited : Bool
  pending : Bool
  tail : Bool

def start (strict : Bool) (x : Node) : Cursor :=
  ⟨strict,false,functionRoot strict x⟩

def wrapped (parent : Option NT) : Bool :=
  [some NT.GeneratorBody,some NT.AsyncFunctionBody,some NT.AsyncGeneratorBody].contains parent

def carries (x : Node) (i : Nat) : Bool :=
  x.symbol.any fun nt => Tail.child nt x.children i

/-- Entering a function restarts translation with its own mode. The
FunctionBody under an async or generator wrapper is compiled as a child
of the wrapper, never as a standalone ordinary function body. -/
def descend (s : Cursor) (x : Node) (i : Nat) (y : Node) : Cursor :=
  let outer := mode s.inherited x
  let inner := outer || childStrict s.pending x y
  let flag := if bodySite y then
    if y.symbol == some .FunctionBody && wrapped x.symbol then false
    else functionRoot inner y
    else s.tail && carries x i
  ⟨inner,if outer then false else pendingArrow x y,flag⟩

def cursor (s : Cursor) (x : Node) : List Nat → Option (Node × Cursor)
  | [] => some (x,s)
  | i::rest => do
    let y ← x.children[i]?
    cursor (descend s x i y) y rest

def visit (origin : StrictOrigin) (x : Node) (path : List Nat) :=
  cursor (start (origin.initial x) x) x path

private theorem inactive {kind : NT} (h : functionCode nt kind = true) :
    Tail.child nt xs i = false := by
  unfold functionCode at h
  split at h
  · rename_i k
    unfold Contains.ordinaryOrGenerator at k
    split at k <;> try contradiction
    all_goals simp [Tail.child] <;> split <;> rfl
  · split at h <;> try contradiction
    all_goals simp [Tail.child] <;> split <;> rfl

private theorem carry_mode {s : Cursor}
    (pending : s.pending = true → x.symbol = some .AsyncArrowHead)
    (on : carries x i = true) :
    (mode s.inherited x || childStrict s.pending x y) = s.inherited := by
  have blocked (z : NT) (tag : x.symbol = some z) (off : Tail.child z x.children i = false) :
      False := by simp [carries,tag,off] at on
  have nc : x.symbol ≠ some .ClassDeclaration :=
    fun h => blocked _ h (by simp [Tail.child];split <;> rfl)
  have ne : x.symbol ≠ some .ClassExpression :=
    fun h => blocked _ h (by simp [Tail.child];split <;> rfl)
  have np : s.pending = false := Bool.eq_false_iff.mpr
    (fun h => blocked _ (pending h) (by simp [Tail.child];split <;> rfl))
  have enter : entersStrictFunction x y = false := by
    unfold entersStrictFunction
    split
    · rename_i n k tag _
      apply Bool.eq_false_iff.mpr
      intro both
      exact blocked n tag (inactive (Bool.and_eq_true_iff.mp both).1)
    · rfl
  simp [mode,beq_eq_false_iff_ne.mpr nc,beq_eq_false_iff_ne.mpr ne,childStrict,enter,np]

private def coherent (parent : Option NT) (x : Node) (seed : Bool) (s : Cursor) : Prop :=
  (s.pending = true → x.symbol = some .AsyncArrowHead) ∧
  s.tail = (s.inherited && if bodySite x then permits parent x else seed)

private theorem initial (a : Bool) (x : Node) : coherent none x false (start a x) := by
  refine ⟨by simp [start],?_⟩
  by_cases h : x.symbol = some .FunctionBody
  · simp [bodySite,start,functionRoot,permits,h,Bool.and_comm]
  by_cases k : x.symbol = some .ConciseBody
  · simp [bodySite,start,functionRoot,permits,k,Bool.and_comm]
  simp [start,functionRoot,permits,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr k]

private theorem next {parent : Option NT} {seed : Bool} {s : Cursor}
    (ok : coherent parent x seed s) :
    coherent x.symbol y (advance parent x i seed) (descend s x i y) := by
  constructor
  · simp only [descend]
    split
    · intro h; contradiction
    simp only [pendingArrow,Bool.and_eq_true_iff,beq_iff_eq]
    exact fun h => h.1.2
  · simp only [descend]
    split
    · unfold functionRoot permits
      change (if y.symbol == some NT.FunctionBody && wrapped x.symbol then _ else _) =
        (_ && (y.symbol == some NT.ConciseBody ||
          y.symbol == some NT.FunctionBody && !wrapped x.symbol))
      by_cases h : y.symbol = some .FunctionBody
      · rw [h]; cases wrapped x.symbol <;> simp [Bool.and_comm]
      · simp [beq_eq_false_iff_ne.mpr h,Bool.and_comm]
    · change (s.tail && carries x i) = (_ && (_ && carries x i))
      cases h : carries x i
      · simp
      · rw [carry_mode ok.1 h,ok.2,Bool.and_assoc]

private theorem leaf {parent : Option NT} {seed : Bool} {s : Cursor}
    (ok : coherent parent x seed s) (hit : invokes x = true) :
    s.tail = (mode s.inherited x && seed) := by
  rw [ok.2]
  unfold invokes at hit
  split at hit <;> first | contradiction | (cases s.inherited <;> rfl)

private theorem correct {parent : Option NT} {seed : Bool} {s : Cursor}
    (ok : coherent parent x seed s) (path : List Nat) :
    (cursor s x path).any (fun p => p.2.tail && invokes p.1) =
      ((atPath s.inherited x path s.pending == some true) && forward parent x seed path) := by
  induction path generalizing parent seed x s with
  | nil =>
    simp only [cursor,atPath,forward,Option.any]
    cases h : invokes x
    · simp
    rw [leaf ok h]
    simp
  | cons i path ih =>
    cases hit : x.children[i]? with
    | none => simp [cursor,atPath,forward,hit]
    | some y =>
      simp only [cursor,atPath,forward,hit,Bind.bind,Option.bind]
      exact ih (next ok)

/-- At every address, without parsing hypotheses or a promise that the
address is valid, strict-aware compilation selects exactly the tail calls
specified by the nearest enclosing body. -/
theorem agreement (origin : StrictOrigin) (root : Node) (path : List Nat) :
    (visit origin root path).any (fun p => p.2.tail && invokes p.1) =
      isInTailPosition origin root path := by
  rw [visit,correct (initial _ _),Bool.eq_iff_iff,isInTailPosition_iff]
  simp only [Bool.and_eq_true_iff,beq_iff_eq,start,isStrict]

theorem flag {s : Cursor} (seen : visit origin root path = some (x,s))
    (call : invokes x = true) : s.tail = isInTailPosition origin root path := by
  rw [← agreement,seen];simp [call]


variable {s : Cursor}

theorem cursor_append (s : Cursor) (x : Node) (a b : List Nat) :
    cursor s x (a ++ b) =
      (cursor s x a).bind fun p => cursor p.2 p.1 b := by
  induction a generalizing s x with
  | nil => rfl
  | cons i a ih =>
    cases h : x.children[i]? <;> simp [cursor,h,ih]

theorem child_visit (seen : visit origin root path = some (x,s))
    (hit : x.children[i]? = some y) :
    visit origin root (path ++ [i]) = some (y,descend s x i y) := by
  unfold visit at *
  rw [cursor_append,seen]
  simp [cursor,hit]

theorem address (seen : visit origin root path = some (x,s)) :
    AnnexC.occurrence root path = some x ∧
    isStrict origin root path = some (mode s.inherited x) := by
  suffices ∀ n z, cursor z n path = some (x,s) →
      AnnexC.occurrence n path = some x ∧
      atPath z.inherited n path z.pending = some (mode s.inherited x)
    from this _ _ seen
  clear seen
  induction path with
  | nil =>
    intro n z eq
    cases eq
    exact ⟨rfl,rfl⟩
  | cons i path ih =>
    intro n z eq
    cases h : n.children[i]? with
    | none => simp [cursor,h] at eq
    | some y =>
      simp only [cursor,h,Bind.bind,Option.bind] at eq
      simp only [AnnexC.occurrence,atPath,h,Bind.bind,Option.bind]
      exact ih _ _ eq

/-- Whenever a directly compiled child is itself an invocation, the
actual flag expression in compileNode can be replaced by the static query
at its absolute address. This includes multiple copies of the same text. -/
theorem child_flag (seen : visit origin root path = some (.production nt ts ρ xs,s))
    (hit : xs[i]? = some y) (call : invokes y = true) :
    (Tail.child nt xs i && s.tail) = isInTailPosition origin root (path ++ [i]) := by
  have no : bodySite y = false := by
    unfold invokes at call
    split at call <;> first | contradiction | rfl
  rw [Bool.and_comm,← flag (child_visit seen hit) call]
  simp [descend,no,carries,Node.symbol,Node.children,Option.any]

variable {r : Realm} {cfg : Config} {opts : ScriptSyntax.Options} {site : List Nat}

/-- Equality of the actual monadic traversal, including short-circuit
failure, with the traversal that uses the source query at every immediate
call. The template-identity path may differ from the syntax address. -/
theorem compiler_children (seen : visit origin root path = some (.production nt ts ρ xs,s)) :
    pieces r opts nt xs site cfg s.tail =
    ((Node.foldChildren (compileNode r opts) xs).zipIdx.mapM fun (f,i) => do
      let selected := if xs[i]?.any invokes then isInTailPosition origin root (path ++ [i])
        else Tail.child nt xs i && s.tail
      let part ← f (i::site) cfg selected
      if nt == .IfStatement then ifArm cfg xs[i]? part else pure part) := by
  have eq (j : Nat) :
      (if xs[j]?.any invokes then isInTailPosition origin root (path ++ [j])
       else Tail.child nt xs j && s.tail) = (Tail.child nt xs j && s.tail) := by
    split
    · rename_i call
      cases h : xs[j]? with
      | none => simp [h] at call
      | some y =>
        rw [h] at call
        exact (child_flag seen h call).symm
    · rfl
  simp only [eq,pieces]

theorem entry (ok : runtimeCoversReady root = true) (strict : cfg.strict = origin.initial root) :
    translateBody r cfg opts root site =
      compile r opts root site cfg (start (origin.initial root) root).tail := by
  rw [translateBody,ok]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,start,← strict]
  rfl

/-- The ordinary/concise roots enable tail calls in strict code only.
Both generator wrappers, both async function wrappers, async concise
bodies, field initializers and static-block bodies enter with false. -/
theorem entry_kinds (strict : Bool) (tag : x.symbol = some nt) :
    (start strict x).tail = true ↔ strict = true ∧ (nt = .FunctionBody ∨ nt = .ConciseBody) := by
  simp [start,functionRoot,tag,and_comm]

theorem suppressed_wrapper {us : Stream} {σ : Env} {ys : List Node}
    (kind : nt ∈ [NT.GeneratorBody,.AsyncGeneratorBody,.AsyncFunctionBody]) :
    (descend s (.production nt ts ρ xs) i (.production .FunctionBody us σ ys)).tail =
      (Tail.child nt xs i && s.tail) ∧
      (Tail.child nt xs i && s.tail) = false := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
  have off : Tail.child nt xs i = false := by
    rcases kind with rfl|rfl|rfl <;> simp [Tail.child] <;> split <;> rfl
  rw [off,Bool.false_and]
  rcases kind with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

end Ecma262.Runtime.TailPositionAudit
