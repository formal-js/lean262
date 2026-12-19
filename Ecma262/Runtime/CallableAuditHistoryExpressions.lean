module

public import Ecma262.Runtime.CallableAuditHistoryLookup

@[expose] public section

namespace Ecma262.Runtime.CallableAudit.Nested
open Invariants InvariantAudit
open InvariantAudit.Inherited
open InvariantAudit.Callable (engine)
open TemplateAudit (Exact)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {δ : Dispatch} {h f mid : Heap} {i fn : ObjectId} {c : Cell}
  {k : Key} {g s : Accessor} {e b : Bool} {recv v : Value}
  {r home : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {P : ObjectId → Prop} {seen : Ledger}
local notation "D" => engine r opts host policy

variable {t : Heap} {holder it : ObjectId} {id : EnvId} {slots : FunctionSlots} {args : List Value}
  {outer : FunctionEnv} {name : JSString} {ans : Outcome α} {p : Program α} {a : Property}

variable {need : Request → Prop} {allowed : ObjectId → Prop} {x : Evaluation}

def asValue (work : Program Value) : Evaluation := do return .value (← work)

inductive Expression (home : Realm) (need : Request → Prop) : Evaluation → Prop where
  | constant (val : Value) : Expression home need (.done (.value val))
  | self : Expression home need (asValue resolveThisBinding)
  | get {key : JSString} (read : need (.read (.str key))) : Expression home need (member home key)
  | erase (key : JSString) : Expression home need (asValue (unary home .delete (member home key)))
  | put {key : JSString} {rhs : Evaluation} (write : need (.write (.str key)))
      (value : Expression home need rhs) :
      Expression home need (asValue (assign home (member home key) false none (.expression rhs)))
  | comma {a b : Evaluation} (first : Expression home need a) (second : Expression home need b) :
      Expression home need (asValue (Runtime.comma home a b))
  | logical {a b : Evaluation} (op : Logical)
      (first : Expression home need a) (second : Expression home need b) :
      Expression home need (asValue (logicalExpression home a op b))
  | choose {a b c : Evaluation} (test : Expression home need a)
      (yes : Expression home need b) (no : Expression home need c) :
      Expression home need (asValue (conditional home a b c))

theorem Safe.value {work : Program Value} (ok : Safe δ h work) :
    Safe δ h (evalValue home (asValue work)) := by
  simp only [evalValue,asValue,Bind.bind,Program.bind_assoc]
  exact ok.bind (fun _ v _ => .pure v)

theorem Safe.first {k : α → Program β} {val : α} (ex : Exact δ h p h val)
    (more : Safe δ h (k val)) : Safe δ h (p.bind k) :=
  fun _ _ run => more _ _ ((ProxyAudit.exact_bind ex).mp run)

def field (i : ObjectId) (k : JSString) : Operand :=
  .ref (evaluatePropertyAccessWithIdentifierKey (.object i) k true)

theorem Captured.member (cap : Captured h i) :
    Exact δ h (CallableAudit.member home name) h (field i name) := by
  intro f out
  simp only [CallableAudit.member,evalValue,Bind.bind,Program.bind_assoc,
    ProxyAudit.exact_bind (cap.resolve (δ := δ))]
  exact ArrayInstances.done_iff

theorem Safe.get (look : Safe δ h (invoke i (.get (.str name) (.object i)))) :
    Safe δ h (getValue home (field i name)) := by
  unfold getValue
  apply Safe.bind
  · exact look.bind (fun _ v _ => .pure (v,field i name))
  exact fun _ pair _ => .pure pair.1

theorem Safe.put (store : Safe δ h (invoke i (.set (.str name) v (.object i)))) :
    Safe δ h (putValue home (field i name) v) := by
  change Safe δ h ((invoke i (.set (.str name) v (.object i))).bind
    (fun ok => if !ok && true then .raise .typeError else .done ()))
  apply store.bind
  intro t ok _
  split
  · exact .fault _
  exact .pure _

theorem Safe.del (drop : Safe δ h (invoke i (.delete (.str name)))) :
    Safe δ h (deleteOperand home (field i name)) := by
  change Safe δ h ((invoke i (.delete (.str name))).bind
    (fun ok => if !ok && true then .raise .typeError else .done ok))
  apply drop.bind
  intro t ok _
  split
  · exact .fault _
  exact .pure _

/-- All calls are checked in the heap at which their lookup occurs.
In particular, the RHS of an assignment may remove the accessor that
occupied its key when the LHS was first evaluated. -/
theorem Expression.safe (expr : Expression home need x)
    (chain : Chain opts h need allowed i) (cap : Captured h i)
    (calls : ∀ t, Move h t → ∀ fn, allowed fn → Invocable D t fn) :
    Safe D h (evalValue home x) := by
  induction expr generalizing h with
  | constant v => exact .pure v
  | self => exact .value (.exactly cap.resolve (.refl _))
  | get yes => exact .first cap.member (.get (chain.read (calls h (.refl _)) yes _))
  | erase key =>
    obtain ⟨_,atI⟩ := chain.receiver (r := r) (host := host) (policy := policy)
    apply Safe.value
    unfold unary
    apply Safe.first cap.member
    apply Safe.bind
    · exact .del (.erase atI)
    exact fun _ ok _ => .pure (Value.boolean ok)
  | put yes _ ih =>
    apply Safe.value
    unfold assign
    apply Safe.first cap.member
    simp only [Bool.false_eq_true,↓reduceIte,AssignmentRhs.evaluate,Bind.bind]
    apply (ih chain cap calls).bind
    intro t val changed
    have later := chain.later changed.toMove
    obtain ⟨_,atI⟩ := later.receiver (r := r) (host := host) (policy := policy)
    have write := later.write (calls t changed.toMove) yes val atI
    exact (Safe.put write).bind (fun _ _ _ => .pure val)
  | comma _ _ left right =>
    apply Safe.value
    apply (left chain cap calls).bind
    intro t _ changed
    exact right (chain.later changed.toMove) (cap.later changed)
      (fun _ next => calls _ (changed.toMove.trans next))
  | logical _ _ _ left right =>
    apply Safe.value
    apply (left chain cap calls).bind
    intro t _ changed
    split
    · exact right (chain.later changed.toMove) (cap.later changed)
        (fun _ next => calls _ (changed.toMove.trans next))
    exact .pure _
  | choose _ _ _ test yes no =>
    apply Safe.value
    apply (test chain cap calls).bind
    intro t _ changed
    split
    · exact yes (chain.later changed.toMove) (cap.later changed)
        (fun _ next => calls _ (changed.toMove.trans next))
    exact no (chain.later changed.toMove) (cap.later changed)
      (fun _ next => calls _ (changed.toMove.trans next))

theorem Safe.finish (ok : Safe δ h (evalValue home x)) :
    Safe δ h (CallableAudit.finish (returnStatement home (some x))) := by
  unfold CallableAudit.finish returnStatement
  simp only [Bind.bind,Program.bind_assoc]
  exact ok.bind (fun _ v _ => .pure v)

end Ecma262.Runtime.CallableAudit.Nested
