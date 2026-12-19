module

public import Ecma262.Runtime.ProxyReentry.Order

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {δ : Dispatch}

theorem eval_guard (act : Response) (test : Prop) [Decidable test] (x : α) :
    eval act (guard test x) = guardResult test x := by
  by_cases ok : test <;> simp [guard,guardResult,ok,eval]

theorem eval_conceal (t : ObjectId) (k : Key) :
    eval (execute δ) (conceal t k) = absent δ t k := by
  simp only [conceal,eval,execute,absent]
  congr 1
  funext old
  rcases old with _|⟨_,_,_|_⟩ <;> simp [hide,eval,execute,eval_guard]

theorem eval_stable (t : ObjectId) (p : Option ObjectId) :
    eval (execute δ) (stable t p) = stableProto δ t p := by
  simp only [stable,eval,execute,stableProto]
  congr 1
  funext b
  cases b <;> simp [eval,execute,eval_guard]

theorem eval_scan (t : ObjectId) (ks : List Key) :
    eval (execute δ) (scan t ks) = inspect δ t ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [scan,eval,execute,ih,inspect]

theorem eval_compare (t : ObjectId) (ks : List Key) :
    eval (execute δ) (compare t ks) = readKeys δ t ks := by
  simp only [compare,eval,execute,eval_scan,eval_guard,readKeys]

private theorem eval_branch (act : Response) (p : Prop) [Decidable p] (a b : Order α) :
    eval act (if p then a else b) = if p then eval act a else eval act b := by
  split <;> rfl

variable {m : Method α} {name : Key} {action : Trap → Program α}

theorem eval_chosen (a : Trap) (row : table m = some (name,action)) :
    eval (execute δ) (chosen a m) = run δ (action a) := by
  cases m <;> simp only [table,Option.some.injEq,Prod.mk.injEq] at row <;>
    first | contradiction | obtain ⟨rfl,rfl⟩ := row
  all_goals
    simp only [chosen,prepare,eval,execute,followed_success,validate,
      prototype_eq,setProto_eq,extensible_eq,prevent_eq,own_eq,define_eq,read_eq,write_eq,
      has_eq,delete_eq,keys_eq,apply_eq,construct_eq,ProxyAudit.boolean,
      CallAudit.followed_assoc,eval_branch,eval_guard,eval_conceal,eval_stable,eval_compare,Ecma262.Runtime.ArgumentAudit.followed_done]
  all_goals
    repeat' first | rfl | (congr 1;funext value;cases value <;>
      simp only [eval,execute,eval_stable,eval_guard,eval_conceal])
  congr 1
  funext list
  congr 1
  funext val
  cases val <;> rfl

variable {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {h f : Heap} {p t u : ObjectId} {out : Outcome α}
local notation "D" => ecmaDispatch r opts host policy

/-- No freshness, stability, directness or completion hypotheses on GetMethod,
the handler function, the target, or any conversion. Only the proxy slots on
entry and the selected row of the proxy handler table are used. -/
theorem actual (active : Active h p t u) (row : table m = some (name,action)) :
    Runs D h (invoke p m) f out ↔
    eval (execute D) (order (current h r) t u name m) h f out := by
  refine (active.traps row).trans ?_
  simp only [order,eval,execute,followed]
  constructor
  · rintro (⟨mid,lookup,run⟩|⟨mid,fn,lookup,run⟩|bad)
    · exact .inl ⟨mid,none,lookup,Conventions.method_iff.mp run⟩
    · exact .inl ⟨mid,some fn,lookup,(congrFun (congrFun (congrFun
        (eval_chosen (δ := D) ⟨current h r,t,u,fn⟩ row) mid) f) out).mpr run⟩
    exact .inr bad
  rintro (⟨mid,_|fn,lookup,next⟩|bad)
  · exact .inl ⟨mid,lookup,Conventions.method_iff.mpr next⟩
  · refine .inr (.inl ⟨mid,fn,lookup,?_⟩)
    change eval (execute D) (chosen _ m) _ _ _ at next
    rw [eval_chosen _ row] at next
    exact next
  exact .inr (.inr bad)
end Ecma262.Runtime.ProxyReentry
