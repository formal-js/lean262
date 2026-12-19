module

public import Ecma262.Runtime.ProxyReentry.Exact

@[expose] public section

namespace Ecma262.Runtime.ProxyReentry
open ReferenceRecords ProxyAudit
open Proxy (Trap)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000


structure Event where
  {result : Type}
  phase : Phase result
  before : Heap
  after : Heap
  answer : Outcome result

def Event.real (act : Response) (e : Event) := act e.phase e.before e.after e.answer

/-- A finite outer invocation with all intermediate heaps. A failing
sub-operation has no continuation. A failed local check does not add
an event, overwrite a prior throw, or roll back the preceding effects. -/
inductive Path (act : Response) : {α : Type} → Order α → Heap → Heap → Outcome α → List Event → Prop
  | done (h : Heap) (x : α) : Path (@act) (.ret x) h h (.ok x) []
  | fault (h : Heap) : Path (@act) (.reject : Order α) h h (.error (.fault .typeError)) []
  | run {op : Phase α} (exec : act op h f out) :
      Path (@act) (.op op) h f out [⟨op,h,f,out⟩]
  | next {prior : Order β} {k : β → Order α} (first : Path (@act) prior h i (.ok v) xs)
      (rest : Path (@act) (k v) i f out ys) : Path (@act) (.seq prior k) h f out (xs ++ ys)
  | stop {prior : Order β} {k : β → Order α} (first : Path (@act) prior h f (.error err) xs) :
      Path (@act) (.seq prior k) h f (.error err) xs

variable {act other : Response} {plan : Order α} {h i f : Heap} {out : Outcome α} {xs : List Event}

theorem path_iff :
    eval act plan h f out ↔ ∃ events, Path act plan h f out events := by
  induction plan generalizing h f with
  | ret x =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨_,.done _ _⟩
    · rintro ⟨_,p⟩;cases p;exact ⟨rfl,rfl⟩
  | reject =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨_,.fault _⟩
    · rintro ⟨_,p⟩;cases p;exact ⟨rfl,rfl⟩
  | op op =>
    constructor
    · exact fun run => ⟨_,.run run⟩
    · rintro ⟨_,p⟩;cases p;assumption
  | seq prior k first next =>
    rw [eval,followed]
    constructor
    · rintro (⟨j,v,run,rest⟩|⟨err,run,rfl⟩)
      · obtain ⟨xs,l⟩ := first.mp run
        obtain ⟨ys,r⟩ := (next v).mp rest
        exact ⟨_,.next l r⟩
      obtain ⟨xs,p⟩ := first.mp run
      exact ⟨_,.stop p⟩
    rintro ⟨_,p⟩
    cases p with
    | next l r => exact .inl ⟨_,_,first.mpr ⟨_,l⟩,(next _).mpr ⟨_,r⟩⟩
    | stop p => exact .inr ⟨_,first.mpr ⟨_,p⟩,rfl⟩

theorem Path.events (run : Path act plan h f out xs) : ∀ e ∈ xs, e.real act := by
  induction run with
  | run action =>
    intro e mem
    cases List.mem_singleton.mp mem
    exact action
  | next _ _ left right =>
    exact fun e mem => (List.mem_append.mp mem).elim (left e) (right e)
  | stop _ ih => exact ih
  | _ => simp

/-- Replay against another small-step interpretation only needs agreement
on operations that actually occurred, including their abrupt results. -/
theorem Path.replay (run : Path act plan h f out xs)
    (ok : ∀ e ∈ xs, e.real other) : Path other plan h f out xs := by
  induction run with
  | done => exact .done _ _
  | fault => exact .fault _
  | run => exact .run (ok _ (.head _))
  | next _ _ left right =>
    exact .next (left fun e mem => ok e (List.mem_append_left _ mem))
      (right fun e mem => ok e (List.mem_append_right _ mem))
  | stop _ ih => exact .stop (ih ok)

/-- A relation may ignore irrelevant changes, including changes to the
handler and the proxy identity's own slots. Only effects on this path
need satisfy it. -/
theorem Path.preserves (run : Path act plan h f out xs) (R : Heap → Heap → Prop)
    (refl : ∀ a, R a a) (trans : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ e ∈ xs, R e.before e.after) : R h f := by
  induction run with
  | done | fault => exact refl _
  | run => exact step _ (.head _)
  | next _ _ left right =>
    exact trans _ _ _ (left fun e mem => step e (List.mem_append_left _ mem))
      (right fun e mem => step e (List.mem_append_right _ mem))
  | stop _ ih => exact ih step

/-- An abrupt completion of any non-local phase is final, even if later
steps could have failed a different invariant check. -/
theorem Path.abrupt (run : Path act plan h f out xs) {e : Event} {err : Abrupt}
    (mem : e ∈ xs) (bad : e.answer = .error err) :
    ∃ earlier, xs = earlier ++ [e] ∧ f = e.after ∧ out = .error err := by
  induction run with
  | done | fault => contradiction
  | run =>
    cases List.mem_singleton.mp mem
    exact ⟨[],rfl,rfl,bad⟩
  | next _ _ left right =>
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨_,_,_,eq⟩ := left l;contradiction
    obtain ⟨ys,eq,fin,res⟩ := right r
    exact ⟨_ ++ ys,by rw [eq,List.append_assoc],fin,res⟩
  | stop _ ih =>
    obtain ⟨ys,eq,fin,res⟩ := ih mem
    exact ⟨ys,eq,fin,by cases res;rfl⟩

variable {r : Realm} {opts : ScriptSyntax.Options} {host : Host} {policy : Option Sort.Policy}
  {p t u : ObjectId} {m : Method α} {name : Key} {action : Trap → Program α}
local notation "D" => ecmaDispatch r opts host policy

theorem paths (active : Active h p t u) (row : table m = some (name,action)) :
    Runs D h (invoke p m) f out ↔
      ∃ events, Path (execute D) (order (current h r) t u name m) h f out events :=
  (actual active row).trans path_iff
end Ecma262.Runtime.ProxyReentry
